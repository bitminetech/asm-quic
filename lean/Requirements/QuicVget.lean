import Proofs.Baseline
import Reference.QuicVget

namespace Quic.Vget

abbrev Word := BitVec 64
abbrev TraceEvent := Word × Option (Word × Nat) × Option (Word × Nat)

def relativeAddress (base : Word) (offset : Nat) : Word :=
  base + BitVec.ofNat 64 offset

def AlignedExtent (base : Word) (size : Nat) : Prop :=
  base.toNat % 8 = 0 ∧ (Quic.Baseline.Region.mk base size).Valid

def Apart (a : Word) (an : Nat) (b : Word) (bn : Nat) : Prop :=
  ∀ i, i < an → ∀ j, j < bn → relativeAddress a i ≠ relativeAddress b j

def wireBytes (available : Word) (readByte : Word → BitVec 8) (input : Word) : List UInt8 :=
  (List.range available.toNat).map fun i => UInt8.ofBitVec (readByte (relativeAddress input i))

/-- The width is public only when the enclosing caller's disclosure policy establishes it. -/
def width (available : Word) (readByte : Word → BitVec 8) (input : Word) : Nat :=
  if available = 0 then 0 else 2 ^ ((readByte input).toNat / 64)

def writeReference (available : Word) (readByte : Word → BitVec 8) (input : Word)
    (unchanged : α) (store : Word → Word → α) : α :=
  match reference (wireBytes available readByte input) with
  | .error _ => unchanged
  | .ok (consumed, value, _) => store (BitVec.ofNat 64 consumed) (BitVec.ofNat 64 value)

def statusWord (available : Word) (readByte : Word → BitVec 8) (input : Word) : Word :=
  match reference (wireBytes available readByte input) with
  | .error status => status.toBitVec
  | .ok _ => 0

def path (base input count output : Word) (available : Word) (width : Nat)
    (loadCount : Nat) (emptyBranch : List Nat) (loadFirst : Nat) (classify : List Nat)
    (failure : List TraceEvent) (storeWidth : Nat) (setup : List Nat)
    (loopBranch : List Nat × List Nat) (loadTail : Nat) (accumulate : List Nat)
    (storeValue : Nat) (finish : List TraceEvent) : List TraceEvent :=
  let atSite := relativeAddress base
  let pure (off : Nat) : TraceEvent := (atSite off, none, none)
  let read (off : Nat) (a : Word) (n : Nat) : TraceEvent := (atSite off, some (a, n), none)
  let write (off : Nat) (a : Word) : TraceEvent := (atSite off, none, some (a, 8))
  [read loadCount count 8] ++ emptyBranch.map pure ++
  (if available = 0 then failure
   else [read loadFirst input 1] ++ classify.map pure ++
    if width ≤ available.toNat then
      [write storeWidth output] ++ setup.map pure ++
      ((List.range (width - 1)).flatMap fun i =>
        loopBranch.1.map pure ++ loopBranch.2.map pure ++
        [read loadTail (relativeAddress input (i + 1)) 1] ++ accumulate.map pure) ++
      loopBranch.1.map pure ++ [write storeValue (relativeAddress output 8)] ++ finish
    else failure)

end Quic.Vget
