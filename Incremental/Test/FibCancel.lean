module

import all Incremental.Shake.Cancel
import all Incremental.Test.Fibonacci

open Std (DHashMap)

namespace Incremental.Test.FibCancel

open Fibonacci

abbrev hR : ∀ q, config.R q ↪ UInt64 := fun _ => Hashable.toEmbedding

def assert (cond : Bool) (msg : String) : IO Unit := do
  if !cond then throw (IO.userError msg)

#eval show IO Unit from do
  let cancelRef ← IO.mkRef false
  let b := ShakeCancel config Unit nofun hR tasks cancelRef.get
  let (result, (_, cache)) ← b.build 30 (b.init ())
  match result with
  | .ok v =>
    FibCancel.assert (v.val == 832040) s!"fib 30 expected 832040, got {v.val}"
    FibCancel.assert (cache.size == 31) s!"expected 31 memos, got {cache.size}"
  | .error _ => throw (IO.userError "no-cancel run unexpectedly cancelled")

#eval show IO Unit from do
  let cancelRef ← IO.mkRef true
  let b := ShakeCancel config Unit nofun hR tasks cancelRef.get
  let (result, (_, cache)) ← b.build 30 (b.init ())
  match result with
  | .ok _ => throw (IO.userError "pre-cancelled run unexpectedly succeeded")
  | .error _ =>
    FibCancel.assert (cache.size == 0) s!"expected 0 memos before any work, got {cache.size}"

#eval show IO Unit from do
  let cancelRef ← IO.mkRef false
  let counterRef ← IO.mkRef 0
  let onPersist (_q : config.Q) : BaseIO Unit := do
    let n ← counterRef.modifyGet (fun n => (n + 1, n + 1))
    if n == 10 then cancelRef.set true
  let b := ShakeCancel config Unit nofun hR tasks cancelRef.get onPersist
  let (result, (_, cache)) ← b.build 40 (b.init ())
  let count ← counterRef.get
  match result with
  | .ok _ => throw (IO.userError s!"expected cancellation; got success with {count} persists")
  | .error _ =>
    FibCancel.assert (count == 10) s!"expected cancel after 10 persists; got {count}"
    FibCancel.assert (cache.size == 10) s!"expected 10 memos preserved; got {cache.size}"

end Incremental.Test.FibCancel
