import Expected.QuicTPIntRISCV64CopyBytes
import Expected.QuicTPIntRISCV64Publish
import Expected.QuicTPIntRISCV64Restore

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

structure FinishData where
  sp : Address
  available : Address
  output : Address
  header : Address
  target : Address
  saved : Nat → Address
  payload : CopyMaterial

def finishSize (v : FinishData) : Address := BitVec.ofNat 64 v.payload.wire.length

def finishCapacity (v : FinishData) : CapacityData :=
  ⟨v.sp,v.sp+112+finishSize v,v.available⟩

def finishShort (v : FinishData) : Prop := v.available.toNat < v.payload.wire.length

instance (v : FinishData) : Decidable (finishShort v) := inferInstanceAs (Decidable (_ < _))

def gated (s : RAMMachine) (base : Address) (v : FinishData) : RAMMachine :=
  capacityState s base (finishCapacity v) 4

def publication (s : RAMMachine) (base : Address) (v : FinishData) : RAMMachine :=
  publishDestination (publishedHeader (gated s base v) base v.header (finishSize v)) base v.output

def finishCopy (s : RAMMachine) (base : Address) (v : FinishData) : RAMMachine :=
  copyDone (publication s base v) base 3 v.payload

def finishRestore (s : RAMMachine) (base : Address) (v : FinishData) : RAMMachine :=
  if finishShort v then gated s base v else successStatus (finishCopy s base v) base

def finishDone (s : RAMMachine) (base : Address) (v : FinishData) : RAMMachine :=
  let loaded := restoreState (finishRestore s base v) base v.saved 13
  returnedState (restoredStack loaded base v.sp) base v.target

structure FinishEntry (s : RAMMachine) (base : Address) (v : FinishData) : Prop where
  cap : CapacityEntry s base (finishCapacity v)
  bounded : v.payload.wire.length ≤ 24
  dst : v.payload.pointers.dst = v.output+8
  src : v.payload.pointers.src = v.sp+112
  publish : ¬ finishShort v → PublishEntry (gated s base v) base v.output v.header (finishSize v)
  copy : ¬ finishShort v → CopyEntry (publication s base v) base 3 v.payload
  words : CopyWordsRepresent v.payload
  injective : ∀ i j, i < v.payload.wire.length → j < v.payload.wire.length →
    v.payload.physical i = v.payload.physical j → i = j
  splitOutput : ∀ i < 8, ∀ j < v.payload.wire.length,
    (v.header + BitVec.ofNat 64 i).toNat ≠ (v.payload.physical j).toNat
  success : ¬ finishShort v → PublishFetch (finishCopy s base v) base 336
  restore : RestoreEntry (finishRestore s base v) base v.sp v.target v.saved

def FinishExecution (s : RAMMachine) (base : Address) (v : FinishData) : Prop :=
  let q := gated s base v
  let p := publication s base v
  let r := finishRestore s base v
  let t := finishDone s base v
  CopyPath executeCapacity s 4 q ∧
  (¬ finishShort v →
    CopyPath executePublish q 2 p ∧
    CopyPath executeCopySelect p (if copyMask v.payload.pointers = 0 then 4 else 3) (copySelected p base 3 v.payload) ∧
    CopyPath executeWordCopy (copySelected p base 3 v.payload)
      (if copyMask v.payload.pointers = 0 then 7*copyWords v.payload+1 else 0) (copyWordDone p base 3 v.payload) ∧
    CopyPath executeByteCopy (copyWordDone p base 3 v.payload) (7*(copyByteData v.payload).wire.length+1)
      (finishCopy s base v) ∧ CopyPath executePublish (finishCopy s base v) 1 r) ∧
  CopyPath executeRestore r 15 t

def FinishExpected : Prop :=
  ∀ s base v, FinishEntry s base v →
    let t := finishDone s base v
    FinishExecution s base v ∧
    capacityTarget base (finishCapacity v) =
      (if finishShort v then linkedAddress base 338 else linkedAddress base 284) ∧
    t.regs.get? .PC = some v.target ∧ t.regs.get? .x2 = some (v.sp+192) ∧
    (∀ i : Fin 13, t.regs.get? (restoreRegister i) = some (restoreValue i (v.saved i.val))) ∧
    (if finishShort v then t.regs.get? .x10 = some 1 ∧ t.mem = s.mem else
      t.regs.get? .x10 = some 0 ∧
      (∀ i < 8, t.mem[(v.header + BitVec.ofNat 64 i).toNat]? = some ((finishSize v >>> (8 * i)).setWidth 8)) ∧
      (∀ i (hi : i < v.payload.wire.length), t.mem[(v.payload.physical i).toNat]? = some v.payload.wire[i]) ∧
      (∀ p, (∀ i < 8, p ≠ (v.header + BitVec.ofNat 64 i).toNat) →
        (∀ i < v.payload.wire.length, p ≠ (v.payload.physical i).toNat) → t.mem[p]? = s.mem[p]?))

end Quic.TPInt.RISCV64
