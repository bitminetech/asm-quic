import Expected.QuicTPIntRISCV64Grants

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

/-- An aligned load reads the current physical bytes, for any word stored there. -/
def StackLoad (s : RAMMachine) (off physical : Address) : Prop :=
  ∀ value : Address, (∀ j < 8, s.mem[(physical+BitVec.ofNat 64 j).toNat]? =
    some ((value >>> (8*j)).setWidth 8)) →
    (vmem_read (.Regidx 2) off 8 (.Load .Data) false false false).run s = .ok (.Ok value) s

structure SetupRAM (s : RAMMachine) (base : Address) (stage : Fin 3) (v : WriterSetupData) : Prop where
  alignment : v.sp.toNat % 8 = 0
  valWrite : OrdinaryWordWrite (writerBefore s base stage 0) (v.sp+144) v.valuePhysical
  capWrite : OrdinaryWordWrite (writerBefore (writerState s base stage v 2) base stage 2) (v.sp+152) v.capacityPhysical
  dstWrite : OrdinaryWordWrite (writerBefore (writerState s base stage v 3) base stage 3) (v.sp+176) v.cursorPhysical
  fetch : ∀ i : Fin 7, let q := writerState s base stage v i.val
    let off : Nat := writerOffset stage + 2 * (Fin.val i)
    let pc := writerPC base stage i.val
    Sail.BitVec.access pc 0 = 0#1 ∧
    (currentlyEnabled .Ext_Zca).run q = .ok true q ∧
    (currentlyEnabled .Ext_Zicfilp).run q = .ok false q ∧
    ∃ mapping, InitialFetchGranules mapping q pc (halfword off) (halfword (off+2))

structure ResultRAM (s : RAMMachine) (base : Address) (stage : Fin 3) (v : WriterResultData) (cursor size : Address) : Prop where
  targetEven : Sail.BitVec.access (writerResultPC base stage 1) 0 = 0#1
  branchZca : let q := put s .nextPC (writerResultPC base stage 0+2)
    (currentlyEnabled .Ext_Zca).run q = .ok true q
  fetch : ∀ i : Fin 4, PublishFetch (writerResultState s base stage v i.val) base (writerResultOffset stage i.val)
  readCursor : StackLoad (writerResultBefore (writerResultState s base stage v 1) base stage 1) 176 cursor
  readSize : StackLoad (writerResultBefore (writerResultState s base stage v 3) base stage 3) 160 size

structure StageGrant (s : RAMMachine) (base : Address) (stage : Fin 3) (v : WriterSetupData)
    (bound : v.value.toNat < 2^62) (copied : CopyMaterial) (c : Quic.Vput.RISCV64.EntryContext) : Prop where
  bridge : WriterBridgeEntry s base stage v
  setup : SetupRAM (bridgeFinish s base stage v) base stage v
  fetch : NestedCallFetch (writerState (bridgeFinish s base stage v) base stage v 7) base (writerCallIndex stage)
  leaf : WriterGrant (bridgeFinish s base stage v) base stage v c
  dst : copied.pointers.dst = v.cursor
  src : copied.pointers.src = v.sp+168
  bytes : copied.wire = stageWire v.value bound
  repr : CopyWordsRepresent copied
  injective : ∀ i j, i < copied.wire.length → j < copied.wire.length →
    copied.physical i = copied.physical j → i = j
  disjoint : ∀ i < 8, ∀ j < 16, (v.cursorPhysical+BitVec.ofNat 64 i).toNat ≠ (c.physical+BitVec.ofNat 64 j).toNat
  returned : ∀ t trace, Quic.Vput.RISCV64.final c = .ok (some trace) t →
    ResultRAM t base stage (stageResultData v copied) v.cursorPhysical c.physical
  copy : ∀ t trace, Quic.Vput.RISCV64.final c = .ok (some trace) t →
    (∀ j (hj : j < copied.wire.length),
      t.mem[(Quic.Vput.wireAddress c.physical j).toNat]? = some copied.wire[j]) →
    CopyEntry (stageCopyStart t base stage v copied) base (writerResultStage stage) copied

def stageOffset (p : CallPlan) (i : Fin 3) : Nat :=
  if i = 0 then 0 else if i = 1 then (p.stage 0).material.wire.length
  else (p.stage 0).material.wire.length + (p.stage 1).material.wire.length

def scratchAddr (p : CallPlan) (i : Nat) := (p.physicalStack (112 + i)).toNat

def BlockAt (p : CallPlan) (s : RAMMachine) (start : Nat) (bs : List (BitVec 8)) :=
  ∀ j (hj : j < bs.length), s.mem[scratchAddr p (start+j)]? = some bs[j]

structure ScratchMap (p : CallPlan) (i : Fin 3) : Prop where
  dest : ∀ j < (p.stage i).material.wire.length,
    ((p.stage i).material.physical j).toNat = scratchAddr p (stageOffset p i+j)
  prior : ∀ j < stageOffset p i, let q := scratchAddr p j
    (∀ k < (p.stage i).material.wire.length, q ≠ ((p.stage i).material.physical k).toNat) ∧
    (∀ k < 8+(p.stage i).material.wire.length, q ≠ ((p.stage i).leaf.physical + BitVec.ofNat 64 k).toNat) ∧
    (∀ k < 8, q ≠ ((p.stage i).data.valuePhysical + BitVec.ofNat 64 k).toNat) ∧
    (∀ k < 8, q ≠ ((p.stage i).data.capacityPhysical + BitVec.ofNat 64 k).toNat) ∧
    (∀ k < 8, q ≠ ((p.stage i).data.cursorPhysical + BitVec.ofNat 64 k).toNat)

structure CallGrant (s : RAMMachine) (base : Address) (p : CallPlan) : Prop where
  validID : p.input.id.toNat < 2^62
  validValue : p.input.value.toNat < 2^62
  regID : s.regs.get? .x10 = some p.idPointer
  regValue : s.regs.get? .x11 = some p.input.valuePointer
  regCapacity : s.regs.get? .x12 = some p.capacityPointer
  regResult : s.regs.get? .x13 = some p.input.output
  idAligned : p.idPointer.toNat % 8 = 0
  valueAligned : p.input.valuePointer.toNat % 8 = 0
  capAligned : p.capacityPointer.toNat % 8 = 0
  outAligned : p.input.output.toNat % 8 = 0
  stackAligned : p.originalSP.toNat % 16 = 0
  calleeRegs : ∀ i : Fin 13, s.regs.get? (restoreRegister i) = some (restoreValue i (p.saved i.val))
  prologue : SaveChainEntry s base p.originalSP p.savedPhysical p.saved
  savedFrame : ∀ i < 13, ∀ j < 8, onStack p ((p.savedPhysical i+BitVec.ofNat 64 j).toNat)
  setup : SetupEntry (callSaved s base p) base p.input
  widthFetch : NestedCallFetch (setupState (callSaved s base p) base p.input 6) base 0
  widthPlace : WidthGrant (callSaved s base p) base p.input p.width
  widthFrame : ∀ j < 8, onStack p ((p.width.physical+BitVec.ofNat 64 j).toNat)
  stages : ∀ i : Fin 3, ∃ bound : (p.stage i).data.value.toNat < 2^62,
    StageGrant (stageStart base p i) base i (p.stage i).data bound (p.stage i).material (p.stage i).leaf
  stageSP : ∀ i, (p.stage i).data.sp = p.input.frame
  stageFrame : ∀ i : Fin 3, StageFrame p i
  idStage : (p.stage 0).data.value = p.input.id
  widthStage : (p.stage 1).data.value = (Quic.TPInt.widthWord (UInt64.ofBitVec p.input.value) validValue).toBitVec
  valueStage : (p.stage 2).data.value = p.input.value
  firstCursor : (p.stage 0).data.cursor = p.input.frame+112
  nextCursor : (p.stage 1).data.cursor = (p.stage 0).data.cursor+BitVec.ofNat 64 (p.stage 0).material.wire.length
  thirdCursor : (p.stage 2).data.cursor = (p.stage 1).data.cursor+BitVec.ofNat 64 (p.stage 1).material.wire.length
  stackFrame : p.input.frame = frameStack p.originalSP
  finishSP : p.finish.sp = p.input.frame
  finishCapacityArg : p.finish.available = p.input.capacity
  finishOutput : p.finish.output = p.input.output
  finishTarget : p.finish.target = p.target
  finishLink : p.saved 0 = p.target
  finishSaved : p.finish.saved = p.saved
  scratch : ∀ i, ScratchMap p i
  composition : p.finish.payload.wire =
    ((p.stage 0).material.wire ++ (p.stage 1).material.wire) ++ (p.stage 2).material.wire
  finishRAM : BlockAt p (stageDone base 2 (p.stage 2)) 0 p.finish.payload.wire →
    FinishEntry (stageDone base 2 (p.stage 2)) base p.finish

end Quic.TPInt.RISCV64
