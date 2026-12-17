import Proofs.QuicStreamNewARM64Certificate
import Proofs.QuicStreamDropARM64CalleeFrame

namespace Quic.StreamNew.ARM64

open Arm64
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

private abbrev HFin := Fin Quic.AllocSlot.ARM64.words.length

private def integerOp : Instr → Bool
  | .str _ _ _ | .ldr _ _ _ _ _ | .cbz _ _ _ _ | .addSubShift _ _ _ _ _ _ _ | .addSubImm _ _ _ _ _ _
  | .dataProc1 _ _ _ _ | .dataProc2 _ _ _ _ _ | .moveWide _ _ _ _ _ | .bCond _ _ |
    .logicalShift _ _ _ _ _ _ _ | .b _ | .condSelect _ _ _ _ _ _ | .ret _ => true
  | _ => false

private theorem integer_frame (base : Address) (s : State) (ins : Instr) (known : integerOp ins = true) :
    let u := (Quic.AllocSlot.ARM64.program base).evalInst ins s
    (u.tpidrEl0,u.fpsr) = (s.tpidrEl0,s.fpsr) := by
  cases ins <;> simp only [integerOp, Bool.false_eq_true] at known
  all_goals simp only [Program.evalInst, execInstWithSvc,
    execLdr, execStr, execAddSubImm, execAddSubShift, execMoveWide, execDataProc1, execDataProc2,
    execLogicalShift, execCondSelect, execInst, evalAddSub, State.setMem,
    State.setStatus, State.writeReg, State.writeReg64, State.setPState, State.advancePC,
    State.setPC]
  all_goals try rfl
  all_goals (repeat' split <;> try rfl)

private theorem integer_alloc (i : Fin Quic.AllocSlot.ARM64.words.length) :
    integerOp (Quic.AllocSlot.ARM64.instructions[i.val]'(by exact i.isLt)) = true := by
  have checked : ∀ j ∈ List.range 24, integerOp Quic.AllocSlot.ARM64.instructions[j]! = true :=
    by decide +kernel
  have h := checked i.val (List.mem_range.mpr i.isLt)
  simpa only [List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i.val < Quic.AllocSlot.ARM64.instructions.length from i.isLt),
    Option.getD_some] using h

private def noStore : Instr → Bool
  | .ldr _ _ _ _ _ | .cbz _ _ _ _ | .addSubShift _ _ _ _ _ _ _ | .addSubImm _ _ _ _ _ _
  | .dataProc1 _ _ _ _ | .dataProc2 _ _ _ _ _ | .moveWide _ _ _ _ _ | .bCond _ _ |
    .logicalShift _ _ _ _ _ _ _ | .b _ | .condSelect _ _ _ _ _ _ | .ret _ => true
  | _ => false

private theorem noStore_mem (base : Address) (s : State) (ins : Instr) (known : noStore ins = true) :
    ((Quic.AllocSlot.ARM64.program base).evalInst ins s).mem = s.mem := by
  cases ins <;> simp only [noStore, Bool.false_eq_true] at known
  all_goals simp only [Program.evalInst, execInstWithSvc,
    execLdr, execAddSubImm, execAddSubShift, execMoveWide, execDataProc1, execDataProc2,
    execLogicalShift, execCondSelect, execInst, evalAddSub, State.setMem,
    State.setStatus, State.writeReg, State.writeReg64, State.setPState, State.advancePC,
    State.setPC]
  all_goals try rfl
  all_goals (repeat' split <;> try rfl)

private def stores : List Nat := [11, 13, 15, 19]

private theorem noStore_other (i : HFin) (other : i.val ∉ stores) :
    noStore (Quic.AllocSlot.ARM64.instructions[i.val]'(by exact i.isLt)) = true := by
  have checked : (List.range 24).all (fun j => stores.contains j ||
      noStore Quic.AllocSlot.ARM64.instructions[j]!) = true := by decide +kernel
  have bound : i.val < 24 := i.isLt
  have hit := List.all_eq_true.mp checked _ (List.mem_range.mpr bound)
  have no : stores.contains i.val = false := by simpa using other
  simpa only [no, Bool.false_or, List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i.val < Quic.AllocSlot.ARM64.instructions.length from i.isLt),
    Option.getD_some] using hit


private theorem store_eval {base : Address} {i : HFin} (entry : Loaded load a)
    (pos : i.val ∈ stores)
    (safe : inScope os.profile (buffers a) (allocation (Quic.AllocSlot.ARM64.observe base i.val s))) :
    MemoryFrame (mutableAt os.profile (buffers a)) s.mem
      ((Quic.AllocSlot.ARM64.program base).evalInst
        (Quic.AllocSlot.ARM64.instructions[i.val]'(by exact i.isLt)) s).mem := by
  have word (v : Address) (w : Address)
      (fit : inside (buffers a).stateRegion v 8 ∨ inside ((buffers a).stackWrite os.profile) v 8) :
      MemoryFrame (mutableAt os.profile (buffers a)) s.mem (s.mem.write64 v w) :=
    MemoryFrame.word _ _ _ (fun j hj => entry.geometry.write_byte fit hj)
  have word32 (v : Address) (w : BitVec 32)
      (fit : inside (buffers a).stateRegion v 4 ∨ inside ((buffers a).stackWrite os.profile) v 4) :
      MemoryFrame (mutableAt os.profile (buffers a)) s.mem (s.mem.write32 v w) := by
    have h := Quic.StreamDrop.ARM64.MemoryFrame.word32 (allowed := mutableAt os.profile (buffers a))
      s.mem v w (fun j hj => entry.geometry.write_byte fit hj)
    exact ⟨h.outside,h.perm,h.readable⟩
  obtain ⟨i, hi⟩ := i
  simp only [stores, List.mem_cons, List.not_mem_nil, or_false] at pos
  obtain rfl | rfl | rfl | rfl := pos
  all_goals
    simp only [Fin.val_mk, Quic.AllocSlot.ARM64.instructions, List.getElem_cons_zero,
      List.getElem_cons_succ, Program.evalInst, execInstWithSvc,
      execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      BitVec.add_zero, Memory.writeSized, State.setStatus, State.setMem, State.advancePC,
      State.readReg64, Bool.false_eq_true, extendVal, BitVec.setWidth_eq, decide_false, Bool.not_false, Bool.not_true, if_false, if_true]
    simp
    split
    · exact MemoryFrame.refl _ _
    · first | apply word | apply word32
      exact safe.2 (.write, _, _) List.mem_cons_self


theorem allocation_frame (e : Loaded load a) {events}
    (run : Quic.AllocSlot.ARM64.Steps (buffers a).allocEntry events s t)
    (initial : Framed a s)
    (scope : Scoped os.profile (buffers a) (events.map allocation)) :
    Framed a t ∧ (t.tpidrEl0,t.fpsr) = (s.tpidrEl0,s.fpsr) := by
  induction run with
  | nil => exact ⟨initial,rfl⟩
  | @next s u t i events pc actual rest ih =>
    have image := alloc_image e initial
    have fetch := Quic.AllocSlot.ARM64.fetch_instruction image i
    change (Quic.AllocSlot.ARM64.program (buffers a).allocEntry).fetchMem s.mem
      ((buffers a).allocEntry + BitVec.ofNat 64 (4 * i.val)) = _ at fetch
    rw [← pc] at fetch
    have got : u = (Quic.AllocSlot.ARM64.program (buffers a).allocEntry).evalInst
        (Quic.AllocSlot.ARM64.instructions[i.val]'(by exact i.isLt)) s := by
      cases actual with
      | exec _ decoded =>
        rw [fetch] at decoded
        cases decoded
        rfl
      | halt_unmapped _ unmapped => rw [fetch] at unmapped; contradiction
      | extern ext _ _ => contradiction
      | extern_fault ext _ _ => contradiction
    have now : (u.tpidrEl0,u.fpsr) = (s.tpidrEl0,s.fpsr) := by
      rw [got]
      exact integer_frame _ _ _ (integer_alloc i)


    have changed : Framed a u := by
      apply initial.extend
      rw [got]
      by_cases store : i.val ∈ stores
      · exact store_eval e store (scope _ List.mem_cons_self)
      · rw [noStore_mem _ _ _ (noStore_other i store)]
        exact MemoryFrame.refl _ _
    obtain ⟨f,sys⟩ := ih changed (fun x hx => scope _ (List.mem_cons_of_mem _ hx))
    exact ⟨f,sys.trans now⟩

end Quic.StreamNew.ARM64
