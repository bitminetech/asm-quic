import Expected.QuicTPIntRISCV64Width
import Expected.QuicTPIntRISCV64SaveChain
import Expected.QuicTPIntRISCV64Stage
import Expected.QuicTPIntRISCV64Finish

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

structure StagePlan where
  data : WriterSetupData
  material : CopyMaterial
  leaf : Quic.Vput.RISCV64.EntryContext

def writerReturn (c : Quic.Vput.RISCV64.EntryContext) : RAMMachine :=
  match Quic.Vput.RISCV64.final c with
  | .ok (some _) t => t
  | _ => c.initial

def widthReturn (c : Quic.Vlen.RISCV64.EntryContext) : RAMMachine :=
  match Quic.Vlen.RISCV64.final c with
  | .ok (some _) t => t
  | _ => c.initial

def stageDone (base : Address) (i : Fin 3) (p : StagePlan) : RAMMachine :=
  copyDone (stageCopyStart (writerReturn p.leaf) base i p.data p.material) base (writerResultStage i) p.material

structure CallPlan where
  input : SetupData
  originalSP : Address
  idPointer : Address
  capacityPointer : Address
  target : Address
  physicalStack : Nat → Address
  saved : Nat → Address
  savedPhysical : Nat → Address
  width : Quic.Vlen.RISCV64.EntryContext
  stage : Fin 3 → StagePlan
  finish : FinishData

def onStack (p : CallPlan) (addr : Nat) : Prop :=
  ∃ i < 192, addr = (p.physicalStack i).toNat

def callSaved (s : RAMMachine) (base : Address) (p : CallPlan) : RAMMachine :=
  saveState s base p.originalSP p.savedPhysical p.saved 13

def stageStart (base : Address) (p : CallPlan) (i : Fin 3) : RAMMachine :=
  if i = 0 then widthReturn p.width else
    if i = 1 then stageDone base 0 (p.stage 0) else stageDone base 1 (p.stage 1)

def tpWire (p : CallPlan) (validID : p.input.id.toNat < 2^62)
    (validValue : p.input.value.toNat < 2^62) : List UInt8 :=
  let v := UInt64.ofBitVec p.input.value
  Quic.Vput.encode (UInt64.ofBitVec p.input.id) validID ++
    Quic.Vput.encode (Quic.TPInt.widthWord v validValue) (Quic.TPInt.widthWord_valid v validValue) ++
    Quic.Vput.encode v validValue

structure StageFrame (p : CallPlan) (i : Fin 3) : Prop where
  copy : ∀ j < (p.stage i).material.wire.length, onStack p ((p.stage i).material.physical j).toNat
  leaf : ∀ j < 8+(p.stage i).material.wire.length,
    onStack p (((p.stage i).leaf.physical+BitVec.ofNat 64 j).toNat)
  value : ∀ j < 8, onStack p (((p.stage i).data.valuePhysical+BitVec.ofNat 64 j).toNat)
  capacity : ∀ j < 8, onStack p (((p.stage i).data.capacityPhysical+BitVec.ofNat 64 j).toNat)
  cursor : ∀ j < 8, onStack p (((p.stage i).data.cursorPhysical+BitVec.ofNat 64 j).toNat)

structure CallEntry (s : RAMMachine) (base : Address) (p : CallPlan) : Prop where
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
  widthPlace : WidthPlacement (callSaved s base p) base p.input p.width
  widthFrame : ∀ j < 8, onStack p ((p.width.physical+BitVec.ofNat 64 j).toNat)
  stages : ∀ i : Fin 3, ∃ bound : (p.stage i).data.value.toNat < 2^62,
    StageEntry (stageStart base p i) base i (p.stage i).data bound (p.stage i).material (p.stage i).leaf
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
  wire : p.finish.payload.wire = (tpWire p validID validValue).map UInt8.toBitVec
  finish : FinishEntry (stageDone base 2 (p.stage 2)) base p.finish

def StageExecution (s : RAMMachine) (base : Address) (i : Fin 3) (p : StagePlan) : Prop :=
  let w := bridgeFinish s base i p.data
  let t := writerReturn p.leaf
  let a := stageCopyStart t base i p.data p.material
  let r := writerResultStage i
  CopyPath executeWriterBridge s (if i = 0 then 2 else 1) w ∧
  CopyPath executeWriterSetup w 7 (writerState w base i p.data 7) ∧
  (retireFetched executePrologue).run (writerState w base i p.data 7) = .ok true p.leaf.initial ∧
  (∃ trace, Quic.Vput.RISCV64.final p.leaf = .ok (some trace) t) ∧
  p.leaf.base = callTarget base (writerCallIndex i) ∧ p.leaf.target = callResume base (writerCallIndex i) ∧
  CopyPath executeWriterResult t 4 a ∧
  CopyPath executeCopySelect a (if copyMask p.material.pointers = 0 then 4 else 3) (copySelected a base r p.material) ∧
  CopyPath executeWordCopy (copySelected a base r p.material)
    (if copyMask p.material.pointers = 0 then 7*copyWords p.material+1 else 0) (copyWordDone a base r p.material) ∧
  CopyPath executeByteCopy (copyWordDone a base r p.material) (7*(copyByteData p.material).wire.length+1) (stageDone base i p)

def CallExecution (s : RAMMachine) (base : Address) (p : CallPlan) : Prop :=
  let saved := callSaved s base p
  let setup := setupState saved base p.input 6
  ProloguePath s (base :: (List.range 13).map (savePC base)) saved ∧
  CopyPath executeSetup saved 6 setup ∧
  (retireFetched executePrologue).run setup = .ok true p.width.initial ∧
  p.width.base = callTarget base 0 ∧ p.width.target = callResume base 0 ∧
  (∃ trace, Quic.Vlen.RISCV64.final p.width = .ok (some trace) (widthReturn p.width)) ∧
  (∀ i : Fin 3, StageExecution (stageStart base p i) base i (p.stage i)) ∧
  FinishExecution (stageDone base 2 (p.stage 2)) base p.finish

def CallAtExpected (base : Address) : Prop :=
  ∀ s p (e : CallEntry s base p),
    let t := finishDone (stageDone base 2 (p.stage 2)) base p.finish
    let wire := tpWire p e.validID e.validValue
    CallExecution s base p ∧
    t.regs.get? .PC = some p.target ∧ t.regs.get? .x2 = some p.originalSP ∧
    (∀ i : Fin 13, t.regs.get? (restoreRegister i) = s.regs.get? (restoreRegister i)) ∧
    (if p.input.capacity.toNat < wire.length then
      t.regs.get? .x10 = some 1 ∧ (∀ a, ¬ onStack p a → t.mem[a]? = s.mem[a]?)
    else
      t.regs.get? .x10 = some 0 ∧
      (∀ i < 8, t.mem[(p.finish.header + BitVec.ofNat 64 i).toNat]? =
        some ((BitVec.ofNat 64 wire.length >>> (8 * i)).setWidth 8)) ∧
      (∀ i (hi : i < wire.length), t.mem[(p.finish.payload.physical i).toNat]? = some wire[i].toBitVec) ∧
      (∀ a, ¬ onStack p a →
        (∀ i < 8, a ≠ (p.finish.header + BitVec.ofNat 64 i).toNat) →
        (∀ i < wire.length, a ≠ (p.finish.payload.physical i).toNat) → t.mem[a]? = s.mem[a]?)) ∧
    Quic.TPInt.result ⟨p.input.id.toNat,e.validID⟩ ⟨p.input.value.toNat,e.validValue⟩ (UInt64.ofBitVec p.input.capacity) =
      (if p.input.capacity.toNat < wire.length then .error 1 else .ok wire)

def CallExpected : Prop := ∀ base, CallAtExpected base

end Quic.TPInt.RISCV64
