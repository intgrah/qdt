module

public import Qdt.Elab
public import Qdt.Frontend.Desugar


namespace Qdt

set_option warn.sorry false

open Lean (Name)
open Std (DHashMap HashMap HashSet)
open System (FilePath)
open Frontend (Ast SourceMap)
open Frontend.Parser (ParseError)
open Incremental

def getFieldString (_structName fieldName : Name) : Option String :=
  if !fieldName.isAtomic then none
  else match fieldName with
  | .str .anonymous s => some s
  | _ => none

def buildOwnerIndex (prog : Ast) : HashMap Name Nat × Array Diagnostic := Id.run do
  let .node _ progCs := prog | return (HashMap.emptyWithCapacity 0, #[])
  let mut m : HashMap Name Nat := HashMap.emptyWithCapacity 4096
  let mut diags : Array Diagnostic := #[]
  for h : idx in [:progCs.size] do
    let cmd := progCs[idx]
    let names : List Name :=
      if let some d := Definition.parse cmd then [d.name]
      else if let some a := Axiom.parse cmd then [a.name]
      else if let some ind := Inductive.parse cmd then
        ind.name :: ind.recName :: ind.ctors.map (ind.name.append ·.name)
      else if let some s := Structure.parse cmd then
        s.name :: s.mkName :: s.recName ::
          s.fields.filterMap fun field => (s.name.str ·) <$> getFieldString s.name field.name
      else if (Example.parse cmd).isSome then [(`_example).num idx]
      else []
    for name in names do
      if m.contains name then
        diags := diags.push { path := [0, idx], error := .alreadyDefined name }
      else
        m := m.insert name idx
  return (m, diags)

def getDeclName (cmd : Ast) (idx : Nat) : Name :=
  if let some d := Definition.parse cmd then d.name
  else if let some a := Axiom.parse cmd then a.name
  else if let some i := Inductive.parse cmd then i.name
  else if let some s := Structure.parse cmd then s.name
  else if (Example.parse cmd).isSome then (`_example).num idx
  else .anonymous

def getOwner (cmd : Ast) : Option Name :=
  if let some d := Definition.parse cmd then some d.name
  else if let some a := Axiom.parse cmd then some a.name
  else if let some i := Inductive.parse cmd then some i.name
  else if let some s := Structure.parse cmd then some s.name
  else none

def getCommandUnivParams (cmd : Ast) : List Name :=
  if let some d := Definition.parse cmd then d.univParams
  else if let some e := Example.parse cmd then e.univParams
  else if let some a := Axiom.parse cmd then a.univParams
  else if let some i := Inductive.parse cmd then i.univParams
  else if let some s := Structure.parse cmd then s.univParams
  else []

def elabAction (q₀ : Key) (cmd : Ast) : ElabM q₀ (Option Unit) :=
  if let some d := Definition.parse cmd then d.elab q₀
  else if let some e := Example.parse cmd then e.elab q₀
  else if let some a := Axiom.parse cmd then a.elab q₀
  else if let some i := Inductive.parse cmd then i.elab q₀
  else if let some s := Structure.parse cmd then s.elab q₀
  else return

def resolveModule (root : FilePath) (modName : Name) (inputFiles : HashMap FilePath FilePath) : Option FilePath :=
  let rel : FilePath :=
    modName.componentsRev.reverse.map toString
    |> String.intercalate "/"
    |> FilePath.mk
    |>.addExtension "qdt"
  inputFiles[root / rel]?

partial def topoSort (files : List FilePath) (adj : HashMap FilePath (List FilePath)) : List FilePath :=
  let rec visit (f : FilePath) (visited : HashSet FilePath) (sorted : List FilePath) : (HashSet FilePath × List FilePath) :=
    if visited.contains f then (visited, sorted)
    else
      let visited := visited.insert f
      let deps := adj.getD f []
      let (visited, sorted) := deps.foldl (fun (v, s) d => visit d v s) (visited, sorted)
      (visited, f :: sorted)

  let (_, sorted) := files.foldl (fun (v, s) f => visit f v s) (HashSet.emptyWithCapacity 0, [])
  sorted.reverse

partial def collectTransitiveImports (q₀ : Key)
    (frontier : List FilePath) (visited : HashSet FilePath) :
    Task config q₀ (HashSet FilePath) := do
  match frontier with
  | [] => return visited
  | path :: rest =>
    if visited.contains path then
      collectTransitiveImports q₀ rest visited
    else
      let visited := visited.insert path
      let imports ← (Task.fetch (ℭ := config) (q₀ := q₀) (Key.imports path) sorry : Task config q₀ _)
      let mut frontier := rest
      for modName in imports do
        if let some importedPath ← (Task.fetch (ℭ := config) (q₀ := q₀) (Key.moduleFile modName) sorry : Task config q₀ _) then
          frontier := importedPath :: frontier
      collectTransitiveImports q₀ frontier visited

public def tasks : Tasks config
  | .astSourceMap filepath => do
    let some text ← (Task.input (ℭ := config) (q₀ := Key.astSourceMap filepath) (InputKey.text filepath) : Task config (Key.astSourceMap filepath) _) | do
      let (ast, sourceMap) := Frontend.desugarProgram (Frontend.Parser.parse "").1
      return (ast, sourceMap, #[])
    let (cst, parseErrors) := Frontend.Parser.parse text
    let (ast, sourceMap) := Frontend.desugarProgram cst
    let diagnostics : Array Diagnostic := parseErrors.map fun err =>
      let path := match sourceMap.astPathAtPosition err.pos with
        | some p => p
        | none => []
      { path, error := .syntaxError err }
    return (ast, sourceMap, diagnostics)
  | .ast filepath => do
    let (ast, _, _) ← (Task.fetch (ℭ := config) (q₀ := Key.ast filepath) (Key.astSourceMap filepath) sorry : Task config (Key.ast filepath) _)
    return ast
  | .sourceMap filepath => do
    let (_, sourceMap, _) ← (Task.fetch (ℭ := config) (q₀ := Key.sourceMap filepath) (Key.astSourceMap filepath) sorry : Task config (Key.sourceMap filepath) _)
    return sourceMap
  | .imports filepath => do
    let prog ← (Task.fetch (ℭ := config) (q₀ := Key.imports filepath) (Key.ast filepath) sorry : Task config (Key.imports filepath) _)
    let .node _ progCs := prog | return #[]
    let mut result : Array Name := #[]
    for cmd in progCs do
      if let some imp := Import.parse cmd then
        result := result.push imp.moduleName
    return result
  | .moduleFile modName => do
    let some root ← (Task.input (ℭ := config) (q₀ := Key.moduleFile modName) InputKey.projectRoot : Task config (Key.moduleFile modName) _) | return none
    let some inputFiles ← (Task.input (ℭ := config) (q₀ := Key.moduleFile modName) InputKey.inputFiles : Task config (Key.moduleFile modName) _) | return none
    return resolveModule root modName inputFiles
  | .transitiveImports filepath => do
    let imports ← (Task.fetch (ℭ := config) (q₀ := Key.transitiveImports filepath) (Key.imports filepath) sorry : Task config (Key.transitiveImports filepath) _)
    let mut frontier : List FilePath := []
    for modName in imports do
      if let some path ← (Task.fetch (ℭ := config) (q₀ := Key.transitiveImports filepath) (Key.moduleFile modName) sorry : Task config (Key.transitiveImports filepath) _) then
        frontier := path :: frontier
    let result ← collectTransitiveImports (Key.transitiveImports filepath) frontier
      ((HashSet.emptyWithCapacity 1).insert filepath)
    return result.erase filepath
  | .resolveImport filepath name => do
    let files ← (Task.fetch (ℭ := config) (q₀ := Key.resolveImport filepath name) (Key.transitiveImports filepath) sorry : Task config (Key.resolveImport filepath name) _)
    let mut result : Array FilePath := #[]
    for path in files do
      let (decls, _) ← (Task.fetch (ℭ := config) (q₀ := Key.resolveImport filepath name) (Key.declarationIndex path) sorry : Task config (Key.resolveImport filepath name) _)
      if decls.contains name then result := result.push path
    return result
  | .declarationIndex filepath => do
    let prog ← (Task.fetch (ℭ := config) (q₀ := Key.declarationIndex filepath) (Key.ast filepath) sorry : Task config (Key.declarationIndex filepath) _)
    return buildOwnerIndex prog
  | .declScope filepath name currentDecl => do
    let (indexMap, _) ← (Task.fetch (ℭ := config) (q₀ := Key.declScope filepath name currentDecl) (Key.declarationIndex filepath) sorry : Task config (Key.declScope filepath name currentDecl) _)
    match indexMap[name]?, indexMap[currentDecl]? with
    | some nameIdx, some currentIdx => return nameIdx < currentIdx
    | _, _ => return true
  | .declAst filepath name => do
    let (indexMap, _) ← (Task.fetch (ℭ := config) (q₀ := Key.declAst filepath name) (Key.declarationIndex filepath) sorry : Task config (Key.declAst filepath name) _)
    match indexMap[name]? with
    | some idx =>
        let prog ← (Task.fetch (ℭ := config) (q₀ := Key.declAst filepath name) (Key.ast filepath) sorry : Task config (Key.declAst filepath name) _)
        let .node _ progCs := prog | return none
        return progCs[idx]?
    | none => return none
  | .elabOwner filepath owner => do
    let some ast ← (Task.fetch (ℭ := config) (q₀ := Key.elabOwner filepath owner) (Key.declAst filepath owner) sorry : Task config (Key.elabOwner filepath owner) _)
      | return (∅, 1)
    let collectHovers ← (Task.input (ℭ := config) (q₀ := Key.elabOwner filepath owner) InputKey.collectHovers : Task config (Key.elabOwner filepath owner) _)
    let univParams := getCommandUnivParams ast
    let elabCtx : ElabContext := {
      filepath
      univParams
      collectHovers := collectHovers.getD false
      currentDecl := owner
      path := []
    }
    let (_, globalEnv, info) ← (elabAction (Key.elabOwner filepath owner) ast).run (Key.elabOwner filepath owner) elabCtx
    return (globalEnv, info)
  | .elabDecl filepath name => do
    let some ast ← (Task.fetch (ℭ := config) (q₀ := Key.elabDecl filepath name) (Key.declAst filepath name) sorry : Task config (Key.elabDecl filepath name) _)
      | return (none, 1)
    match getOwner ast with
    | some owner =>
        let (globalEnv, info) ← (Task.fetch (ℭ := config) (q₀ := Key.elabDecl filepath name) (Key.elabOwner filepath owner) sorry : Task config (Key.elabDecl filepath name) _)
        return (globalEnv[name]?, info)
    | none =>
        let collectHovers ← (Task.input (ℭ := config) (q₀ := Key.elabDecl filepath name) InputKey.collectHovers : Task config (Key.elabDecl filepath name) _)
        let univParams := getCommandUnivParams ast
        let elabCtx : ElabContext := {
          filepath
          univParams
          collectHovers := collectHovers.getD false
          currentDecl := name
          path := []
        }
        let (_, globalEnv, info) ← (elabAction (Key.elabDecl filepath name) ast).run (Key.elabDecl filepath name) elabCtx
        return (globalEnv[name]?, info)
  | .lookup filepath name => do
    let (result, _) ← (Task.fetch (ℭ := config) (q₀ := Key.lookup filepath name) (Key.elabDecl filepath name) sorry : Task config (Key.lookup filepath name) _)
    return result
  | .lookupInfo filepath name => do
    let (_, info) ← (Task.fetch (ℭ := config) (q₀ := Key.lookupInfo filepath name) (Key.elabDecl filepath name) sorry : Task config (Key.lookupInfo filepath name) _)
    return info
  | .constant filepath name => do
    match ← (Task.fetch (ℭ := config) (q₀ := Key.constant filepath name) (Key.lookup filepath name) sorry : Task config (Key.constant filepath name) _) with
    | some res => return some res
    | none =>
        let paths ← (Task.fetch (ℭ := config) (q₀ := Key.constant filepath name) (Key.resolveImport filepath name) sorry : Task config (Key.constant filepath name) _)
        for path in paths do
          match ← (Task.fetch (ℭ := config) (q₀ := Key.constant filepath name) (Key.lookup path name) sorry : Task config (Key.constant filepath name) _) with
          | some res => return some res
          | none => continue
        return none
  | .reduction filepath name => do
    match ← (Task.fetch (ℭ := config) (q₀ := Key.reduction filepath name) (Key.constant filepath name) sorry : Task config (Key.reduction filepath name) _) with
    | some constant => return constant.reductionInfo?
    | none => return none
  | .type filepath name => do
    match ← (Task.fetch (ℭ := config) (q₀ := Key.type filepath name) (Key.constant filepath name) sorry : Task config (Key.type filepath name) _) with
    | some constant => return some constant.toConstantInfo
    | none => return none
  | .eval _filepath _name _univs => do
    return none
  | .checkFile filepath => do
    let (_, _, parseDiags) ← (Task.fetch (ℭ := config) (q₀ := Key.checkFile filepath) (Key.astSourceMap filepath) sorry : Task config (Key.checkFile filepath) _)
    let (decls, dupDiags) ← (Task.fetch (ℭ := config) (q₀ := Key.checkFile filepath) (Key.declarationIndex filepath) sorry : Task config (Key.checkFile filepath) _)
    let mut allDiags := parseDiags ++ dupDiags
    let directImports ← (Task.fetch (ℭ := config) (q₀ := Key.checkFile filepath) (Key.imports filepath) sorry : Task config (Key.checkFile filepath) _)
    for modName in directImports do
      match ← (Task.fetch (ℭ := config) (q₀ := Key.checkFile filepath) (Key.moduleFile modName) sorry : Task config (Key.checkFile filepath) _) with
      | some _ => pure ()
      | none => allDiags := allDiags.push { path := [], error := .unresolvedImport modName }
    let transImports ← (Task.fetch (ℭ := config) (q₀ := Key.checkFile filepath) (Key.transitiveImports filepath) sorry : Task config (Key.checkFile filepath) _)
    let mut definedBy : HashMap Name (Array FilePath) := HashMap.emptyWithCapacity 4096
    for path in transImports do
      let (importedIndex, _) ← (Task.fetch (ℭ := config) (q₀ := Key.checkFile filepath) (Key.declarationIndex path) sorry : Task config (Key.checkFile filepath) _)
      for (name, _) in importedIndex do
        definedBy := definedBy.insert name ((definedBy.getD name #[]).push path)
    for (name, files) in definedBy.toList do
      if files.size ≥ 2 then
        allDiags := allDiags.push { path := [], error := .duplicateImport name }
    let mut seenIdx : HashSet Nat := HashSet.emptyWithCapacity decls.size
    for (name, idx) in decls.toList do
      if seenIdx.contains idx then continue
      seenIdx := seenIdx.insert idx
      let info ← (Task.fetch (ℭ := config) (q₀ := Key.checkFile filepath) (Key.lookupInfo filepath name) sorry : Task config (Key.checkFile filepath) _)
      allDiags := allDiags ++ info.diagnostics.map fun d => { d with path := d.path ++ [idx] }
    return allDiags
  | .checkModule filepath => do
    let imported ← (Task.fetch (ℭ := config) (q₀ := Key.checkModule filepath) (Key.transitiveImports filepath) sorry : Task config (Key.checkModule filepath) _)
    let mut result : Array (FilePath × Array Diagnostic) := #[]
    for file in imported do
      let diags ← (Task.fetch (ℭ := config) (q₀ := Key.checkModule filepath) (Key.checkFile file) sorry : Task config (Key.checkModule filepath) _)
      result := result.push (file, diags)
    let diags ← (Task.fetch (ℭ := config) (q₀ := Key.checkModule filepath) (Key.checkFile filepath) sorry : Task config (Key.checkModule filepath) _)
    return result.push (filepath, diags)
  | .checkProject => do
      let some inputFiles ← (Task.input (ℭ := config) (q₀ := Key.checkProject) InputKey.inputFiles : Task config Key.checkProject _) | return #[]
      let files := inputFiles.values.eraseDups

      let mut adj : HashMap FilePath (List FilePath) := HashMap.emptyWithCapacity 0
      for file in files do
        let imports ← (Task.fetch (ℭ := config) (q₀ := Key.checkProject) (Key.imports file) sorry : Task config Key.checkProject _)
        let mut fileDeps := []
        for modName in imports do
          if let some path ← (Task.fetch (ℭ := config) (q₀ := Key.checkProject) (Key.moduleFile modName) sorry : Task config Key.checkProject _) then
            fileDeps := path :: fileDeps
        adj := adj.insert file fileDeps

      let sortedFiles := topoSort files adj

      let mut allDiags : Array Diagnostic := #[]
      for file in sortedFiles do
        let diags ← (Task.fetch (ℭ := config) (q₀ := Key.checkProject) (Key.checkFile file) sorry : Task config Key.checkProject _)
        allDiags := allDiags ++ diags

      return allDiags

end Qdt
