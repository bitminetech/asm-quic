import Expected.QuicTPIntRISCV64WriterBridge
import Expected.QuicTPIntRISCV64WriterCall
import Expected.QuicTPIntRISCV64WriterResult
import Expected.QuicTPIntRISCV64CopyBytes
import Expected.QuicTPIntRISCV64CopyCursor

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

structure NestedCallFetch (s : RAMMachine) (base : Address) (i : Fin 4) : Prop where
  atSiteEven : Sail.BitVec.access (callPC base i) 0 = 0#1
  targetEven : Sail.BitVec.access (callTarget base i) 0 = 0#1
  zca : (currentlyEnabled .Ext_Zca).run s = .ok true s
  landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  stagedZca : let q := put s .nextPC (callResume base i)
    (currentlyEnabled .Ext_Zca).run q = .ok true q
  fetch : ∃ m, InitialFetchGranules m s (callPC base i)
    (halfword (callOffset i)) (halfword (callOffset i+2))

def stageWire (value : Address) (bound : value.toNat < 2^62) : List (BitVec 8) :=
  (Quic.Vput.encode (UInt64.ofBitVec value) bound).map UInt8.toBitVec

def stageResultData (v : WriterSetupData) (copied : CopyMaterial) : WriterResultData :=
  ⟨v.sp, v.cursor, BitVec.ofNat 64 copied.wire.length⟩

def stageCopyStart (t : RAMMachine) (base : Address) (stage : Fin 3)
    (v : WriterSetupData) (copied : CopyMaterial) : RAMMachine :=
  writerResultState t base stage (stageResultData v copied) 4

structure StageEntry (s : RAMMachine) (base : Address) (stage : Fin 3) (v : WriterSetupData)
    (bound : v.value.toNat < 2^62) (copied : CopyMaterial) (c : Quic.Vput.RISCV64.EntryContext) : Prop where
  bridge : WriterBridgeEntry s base stage v
  setup : WriterSetupEntry (bridgeFinish s base stage v) base stage v
  fetch : NestedCallFetch (writerState (bridgeFinish s base stage v) base stage v 7) base (writerCallIndex stage)
  leaf : WriterPlacement (bridgeFinish s base stage v) base stage v c
  dst : copied.pointers.dst = v.cursor
  src : copied.pointers.src = v.sp+168
  bytes : copied.wire = stageWire v.value bound
  repr : CopyWordsRepresent copied
  injective : ∀ i j, i < copied.wire.length → j < copied.wire.length →
    copied.physical i = copied.physical j → i = j
  returned : ∀ t trace, Quic.Vput.RISCV64.final c = .ok (some trace) t →
    WriterResultEntry t base stage (stageResultData v copied)
  copy : ∀ t trace, Quic.Vput.RISCV64.final c = .ok (some trace) t →
    CopyEntry (stageCopyStart t base stage v copied) base (writerResultStage stage) copied

def stageEndPC (base : Address) (stage : Fin 3) : Address := bytePC base (writerResultStage stage) 7

def StageExpected : Prop :=
  ∀ s base stage v bound copied c, StageEntry s base stage v bound copied c →
    let b := bridgeFinish s base stage v
    let w := writerState b base stage v 7
    let k := writerCallIndex stage
    let depth := if stage = 0 then 2 else 1
    ∃ t trace,
      let a := stageCopyStart t base stage v copied
      let r := writerResultStage stage
      let u := copyDone a base r copied
      CopyPath executeWriterBridge s depth b ∧
      (∀ i : Fin 7, (retireFetched executeWriterSetup).run (writerState b base stage v i.val) =
        .ok true (writerState b base stage v (i.val+1))) ∧
      (retireFetched executePrologue).run w = .ok true c.initial ∧
      Quic.Vput.RISCV64.final c = .ok (some trace) t ∧
      c.base = callTarget base k ∧ c.target = callResume base k ∧
      (∀ i : Fin 4, (retireFetched executeWriterResult).run (writerResultState t base stage (stageResultData v copied) i.val) =
        .ok true (writerResultState t base stage (stageResultData v copied) (i.val+1))) ∧
      CopyPath executeCopySelect a (if copyMask copied.pointers = 0 then 4 else 3) (copySelected a base r copied) ∧
      CopyPath executeWordCopy (copySelected a base r copied)
        (if copyMask copied.pointers = 0 then 7*copyWords copied+1 else 0) (copyWordDone a base r copied) ∧
      CopyPath executeByteCopy (copyWordDone a base r copied) (7*(copyByteData copied).wire.length+1) u ∧
      u.regs.get? .PC = some (stageEndPC base stage) ∧
      u.regs.get? .x10 = some (v.cursor + BitVec.ofNat 64 copied.wire.length) ∧
      (∀ j (hj : j < copied.wire.length), u.mem[(copied.physical j).toNat]? = some copied.wire[j]) ∧
      (∀ p, (∀ j < copied.wire.length, p ≠ (copied.physical j).toNat) →
        (∀ j < 8+copied.wire.length, p ≠ (c.physical+BitVec.ofNat 64 j).toNat) →
        (∀ j < 8, p ≠ (v.valuePhysical+BitVec.ofNat 64 j).toNat) →
        (∀ j < 8, p ≠ (v.capacityPhysical+BitVec.ofNat 64 j).toNat) →
        (∀ j < 8, p ≠ (v.cursorPhysical+BitVec.ofNat 64 j).toNat) → u.mem[p]? = s.mem[p]?) ∧
      (∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x1 → r ≠ .x10 → r ≠ .x11 →
        r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → u.regs.get? r = s.regs.get? r)

end Quic.TPInt.RISCV64
