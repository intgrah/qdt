module

public import Qdt.Common
public import Qdt.Incremental.Rules

public section

namespace Qdt

open Std (DHashMap HashSet)
open System (FilePath)
open Lean (Name)
open Incremental
open Frontend (Path SourceMap Span)

export Frontend (utf8PosToCodepointPos codepointPosToUtf8Pos)

def elaborateFile
    {tasks : Tasks config} (b : Build config (DHashMap InputKey InputVal) tasks Id Id)
    (filepath : FilePath) : StateM b.σ (ElabInfo × SourceMap) := do
  let (_, sourceMap, _) ← b.run (Key.astSourceMap filepath)
  let (declIndex, _) ← b.run (Key.declarationIndex filepath)
  let diagnostics ← b.run (Key.checkFile filepath)
  let mut hovers : Array HoverInfo := #[]
  let mut seenIdx : HashSet Nat := HashSet.emptyWithCapacity declIndex.size
  for (name, idx) in declIndex.toList do
    if seenIdx.contains idx then continue
    seenIdx := seenIdx.insert idx
    let info : config.R _ ← b.run (Key.lookupInfo filepath name)
    hovers := hovers ++ info.hovers.map fun h => { h with path := h.path ++ [idx] }
  return (⟨diagnostics, hovers⟩, sourceMap)

def lookupHoverAtPosition (sourceMap : SourceMap) (info : ElabInfo)
    (codepointPos : Nat) : Option (HoverContent × List Name × Span) := Id.run do
  let hoverInfos := info.hovers.map fun h => (h.path.reverse, h.hover, h.univParams)

  let some posAstPath := sourceMap.astPathAtPosition codepointPos | return none

  let mut best : Option (Path × HoverContent × List Name × Span) := none
  for len in (List.range posAstPath.length).reverse do
    let astPrefix := posAstPath.take (len + 1)
    for (tyPath, hover, univs) in hoverInfos do
      if tyPath == astPrefix then
        if let some span := sourceMap.spanForAstPath astPrefix then
          match best with
          | none => best := some (astPrefix, hover, univs, span)
          | some (prevPath, _, _, _) =>
              if astPrefix.length > prevPath.length then
                best := some (astPrefix, hover, univs, span)
        break

  match best with
  | none => none
  | some (_, hover, univs, span) => some (hover, univs, span)

end Qdt
