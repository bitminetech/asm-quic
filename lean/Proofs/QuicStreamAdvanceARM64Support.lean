import Proofs.QuicStreamAdvanceARM64Nested
import Proofs.QuicStreamAdvanceARM64LoopState

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

namespace Quic.StreamAdvance.ARM64

open Arm64 Quic.Baseline Quic.StreamAdvance.Registered
open Quic.HeapAlloc.Registered (offset_in)
open Quic.HeapFree.Registered (inside permitted)
open Quic.Put24.Contract (Load)

private theorem write8_other (m : Memory) (a q : Address) (v : BitVec 8) (apart : q ≠ a) :
    (m.write8 a v).read8 q = m.read8 q := by
  simp [Memory.read8, Memory.write8, apart]

theorem MemoryFrame.word32 {allowed : Address → Prop} (m : Memory) (p : Address) (v : BitVec 32)
    (within : ∀ i < 4, allowed (p + BitVec.ofNat 64 i)) :
    MemoryFrame allowed m (m.write32 p v) := by
  refine ⟨?_, fun q => perm_write32 m p q v, fun q w gr =>
    Quic.HeapAlloc.ARM64.readable_write32 m p q v w gr⟩
  intro q no
  have away (i : Nat) (lt : i < 4) : q ≠ p + BitVec.ofNat 64 i := fun eq => no (eq ▸ within i lt)
  simp only [Memory.write32, write8_other _ _ _ _ (away 3 (by decide)),
    write8_other _ _ _ _ (away 2 (by decide)), write8_other _ _ _ _ (away 1 (by decide)),
    write8_other _ _ _ _ (away 0 (by decide))]

private def noStore : Instr → Bool
  | .ldr _ _ _ _ _ | .cbz _ _ _ _ | .addSubShift _ _ _ _ _ _ _ | .addSubImm _ _ _ _ _ _
  | .dataProc1 _ _ _ _ | .dataProc2 _ _ _ _ _ | .moveWide _ _ _ _ _ | .bCond _ _ |
    .logicalShift _ _ _ _ _ _ _ | .b _ | .condSelect _ _ _ _ _ _ | .ret _ => true
  | _ => false

private theorem noStore_mem (base : Address) (s : State) (ins : Instr) (known : noStore ins = true) :
    ((Quic.HeapFree.ARM64.program base).evalInst ins s).mem = s.mem := by
  cases ins <;> simp only [noStore, Bool.false_eq_true] at known
  all_goals simp only [Program.evalInst, execInstWithSvc,
    execLdr, execAddSubImm, execAddSubShift, execMoveWide, execDataProc1, execDataProc2,
    execLogicalShift, execCondSelect, execInst, evalAddSub, State.setMem,
    State.setStatus, State.writeReg, State.writeReg64, State.setPState, State.advancePC,
    State.setPC]
  all_goals try rfl
  all_goals (repeat' split <;> try rfl)

private def stores : List Nat := [16, 33, 35, 39, 40, 46, 48, 50, 52, 56, 57]

private theorem noStore_other (i : HFin) (other : i.val ∉ stores) :
    noStore (Quic.HeapFree.ARM64.instructions[i.val]'(by exact i.isLt)) = true := by
  have checked : (List.range 60).all (fun j => stores.contains j ||
      noStore Quic.HeapFree.ARM64.instructions[j]!) = true := by decide +kernel
  have bound : i.val < 60 := i.isLt
  have hit := List.all_eq_true.mp checked _ (List.mem_range.mpr bound)
  have no : stores.contains i.val = false := by simpa using other
  simpa only [no, Bool.false_or, List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i.val < Quic.HeapFree.ARM64.instructions.length from i.isLt),
    Option.getD_some] using hit

private theorem store_eval {base : Address} {s : State} {i : HFin}
    {p : Quic.HeapFree.Registered.Buffers} (pos : i.val ∈ stores)
    (valid : p.stateRegion.Valid)
    (safe : permitted p Quic.HeapFree.ARM64.image.length 0 (Quic.HeapFree.ARM64.observe base i.val s)) :
    MemoryFrame p.stateRegion.Contains s.mem
      ((Quic.HeapFree.ARM64.program base).evalInst
        (Quic.HeapFree.ARM64.instructions[i.val]'(by exact i.isLt)) s).mem := by
  have word (a : Address) (v : Address) (fit : inside p.stateRegion a 8) :
      MemoryFrame p.stateRegion.Contains s.mem (s.mem.write64 a v) :=
    MemoryFrame.word _ _ _ (fun j hj => offset_in valid fit hj)
  have word32 (a : Address) (v : BitVec 32) (fit : inside p.stateRegion a 4) :
      MemoryFrame p.stateRegion.Contains s.mem (s.mem.write32 a v) :=
    MemoryFrame.word32 _ _ _ (fun j hj => offset_in valid fit hj)
  obtain ⟨i, hi⟩ := i
  simp only [stores, List.mem_cons, List.not_mem_nil, or_false] at pos
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := pos
  all_goals
    simp only [Fin.val_mk, Quic.HeapFree.ARM64.instructions, List.getElem_cons_zero,
      List.getElem_cons_succ, Program.evalInst, execInstWithSvc,
      execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      BitVec.add_zero, Memory.writeSized, State.setStatus, State.setMem, State.advancePC,
      State.readReg64, Bool.false_eq_true, extendVal, BitVec.setWidth_eq, decide_false, Bool.not_false, Bool.not_true, if_false, if_true]
    simp
    split
    · exact MemoryFrame.refl _ _
    · first | apply word | apply word32
      exact safe.2 (.write, _, _) List.mem_cons_self

theorem callee_memory {p : Quic.HeapFree.Registered.Buffers} {s t : State} {events}
    (run : Quic.HeapFree.ARM64.Steps p.entry events s t)
    (image : Quic.HeapFree.ARM64.HasImage p.entry s.mem)
    (leases : Quic.HeapFree.Registered.Leases p Quic.HeapFree.ARM64.image.length 0)
    (scope : ∀ e ∈ events, permitted p Quic.HeapFree.ARM64.image.length 0 e) :
    MemoryFrame p.stateRegion.Contains s.mem t.mem := by
  induction run with
  | nil => exact MemoryFrame.refl _ _
  | @next s u t i events pc actual rest ih =>
    have fetch := Quic.HeapFree.ARM64.fetch_instruction image i
    rw [← pc] at fetch
    have got : u = (Quic.HeapFree.ARM64.program p.entry).evalInst
        (Quic.HeapFree.ARM64.instructions[i.val]'(by exact i.isLt)) s := by
      cases actual with
      | exec _ decoded =>
        rw [fetch] at decoded
        cases decoded
        rfl
      | halt_unmapped _ unmapped => rw [fetch] at unmapped; contradiction
      | extern ext _ _ => contradiction
      | extern_fault ext _ _ => contradiction
    have changed : MemoryFrame p.stateRegion.Contains s.mem u.mem := by
      rw [got]
      by_cases store : i.val ∈ stores
      · exact store_eval store (leases.valid p.stateRegion List.mem_cons_self) (scope _ List.mem_cons_self)
      · rw [noStore_mem _ _ _ (noStore_other i store)]
        exact MemoryFrame.refl _ _
    apply changed.trans
    apply ih (changed.callee image ?_) (fun e he => scope _ (List.mem_cons_of_mem _ he))
    intro j bound inState
    have textValid : (Region.mk p.entry 240).Valid := leases.valid _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have textInside := address_inside p.entry textValid bound
    exact leases.stateApart (Region.mk p.entry 240) (List.mem_cons_of_mem _ List.mem_cons_self) _ inState textInside

end Quic.StreamAdvance.ARM64
