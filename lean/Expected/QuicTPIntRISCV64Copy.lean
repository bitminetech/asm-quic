import Expected.QuicTPIntRISCV64CopySelect
import Expected.QuicTPIntRISCV64WordLoop

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

structure CopyMaterial where
  pointers : CopyPointers
  wire : List (BitVec 8)
  words : Nat → Address
  physical : Nat → Address

def copyWords (v : CopyMaterial) : Nat :=
  if copyMask v.pointers = 0 then v.wire.length / 8 else 0

def copyWordData (v : CopyMaterial) : WordLoopData :=
  ⟨v.pointers.dst,v.pointers.src,(List.range (copyWords v)).map v.words,
    v.wire.length - 8*copyWords v,fun j => v.physical (8 * j)⟩

def copyByteData (v : CopyMaterial) : ByteLoopData :=
  let skipped := 8*copyWords v
  ⟨v.pointers.dst + BitVec.ofNat 64 skipped,v.pointers.src + BitVec.ofNat 64 skipped,
    v.wire.drop skipped,fun j => v.physical (skipped+j)⟩

def copySelected (s : RAMMachine) (base : Address) (stage : Fin 4) (v : CopyMaterial) : RAMMachine :=
  selectState s base stage v.pointers (if copyMask v.pointers = 0 then 4 else 3)

def copyWordDone (s : RAMMachine) (base : Address) (stage : Fin 4) (v : CopyMaterial) : RAMMachine :=
  let q := copySelected s base stage v
  if copyMask v.pointers = 0 then
    wordExit (wordLoopState q base stage (copyWordData v) (copyWords v)) base stage
  else q

def copyDone (s : RAMMachine) (base : Address) (stage : Fin 4) (v : CopyMaterial) : RAMMachine :=
  let q := byteLoopState (copyWordDone s base stage v) base stage (copyByteData v) (copyByteData v).wire.length
  byteExit q base stage

structure CopyEntry (s : RAMMachine) (base : Address) (stage : Fin 4) (v : CopyMaterial) : Prop where
  select : CopySelectEntry s base stage v.pointers
  word : copyMask v.pointers = 0 → WordLoopEntry (copySelected s base stage v) base stage (copyWordData v)
  bytes : ByteLoopEntry (copyWordDone s base stage v) base stage (copyByteData v)
  contig : ∀ (i : Nat), i < copyWords v → ∀ (j : Nat), j < 8 → v.physical (8 * i + j) = v.physical (8 * i) + BitVec.ofNat 64 j

def CopyExpected : Prop :=
  ∀ s base stage v, CopyEntry s base stage v →
    let selected := copySelected s base stage v
    let wordDone := copyWordDone s base stage v
    let done := copyDone s base stage v
    CopyPath executeCopySelect s (if copyMask v.pointers = 0 then 4 else 3) selected ∧
    CopyPath executeWordCopy selected (if copyMask v.pointers = 0 then 7*copyWords v+1 else 0) wordDone ∧
    CopyPath executeByteCopy wordDone (7*(copyByteData v).wire.length+1) done ∧
    done.regs.get? .PC = some (bytePC base stage 7) ∧
    (∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
      r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → done.regs.get? r = s.regs.get? r) ∧
    (∀ a, (∀ j < v.wire.length, a ≠ (v.physical j).toNat) → done.mem[a]? = s.mem[a]?) ∧
    done.mem = (byteLoopImage
      (if copyMask v.pointers = 0 then wordLoopImage s (copyWordData v) (copyWords v) else s)
      (copyByteData v) (copyByteData v).wire.length).mem

end Quic.TPInt.RISCV64
