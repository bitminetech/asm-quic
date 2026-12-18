import Proofs.QuicOnStreamWriteARM64AllocGrant
import Proofs.QuicHistoryReserveARM64CalleeFrame

namespace Quic.OnStreamWrite.ARM64
open Arm64 Quic.Baseline
open Quic.HeapAlloc.Registered (permitted offset_in)
open Quic.HistoryReserve.ARM64 (allocMemory keepAllocator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

private def integerOp : Instr → Bool
  | .str _ _ _ | .ldr _ _ _ _ _ | .cbz _ _ _ _ | .addSubShift _ _ _ _ _ _ _ | .addSubImm _ _ _ _ _ _
  | .dataProc1 _ _ _ _ | .dataProc2 _ _ _ _ _ | .moveWide _ _ _ _ _ | .bCond _ _ |
    .logicalShift _ _ _ _ _ _ _ | .b _ | .condSelect _ _ _ _ _ _ | .bitfield _ _ _ _ _ _ | .ret _ => true
  | _ => false

private theorem integer_frame (base : Address) (s : State) (ins : Instr) (known : integerOp ins = true) :
    let u := (Quic.HeapAlloc.ARM64.program base).evalInst ins s
    (u.tpidrEl0,u.fpsr) = (s.tpidrEl0,s.fpsr) := by
  cases ins <;> simp only [integerOp, Bool.false_eq_true] at known
  all_goals simp only [Program.evalInst, execInstWithSvc,
    execLdr, execStr, execBitfield, execAddSubImm, execAddSubShift, execMoveWide, execDataProc1, execDataProc2,
    execLogicalShift, execCondSelect, execInst, evalAddSub, State.setMem,
    State.setStatus, State.writeReg, State.writeReg64, State.setPState, State.advancePC,
    State.setPC]
  all_goals try rfl
  all_goals (repeat' split <;> try rfl)

private theorem integer_alloc (i : Fin Quic.HeapAlloc.ARM64.words.length) :
    integerOp (Quic.HeapAlloc.ARM64.instructions[i.val]'(by exact i.isLt)) = true := by
  have checked : ∀ j ∈ List.range 58, integerOp Quic.HeapAlloc.ARM64.instructions[j]! = true :=
    by decide +kernel
  have h := checked i.val (List.mem_range.mpr i.isLt)
  simpa only [List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i.val < Quic.HeapAlloc.ARM64.instructions.length from i.isLt),
    Option.getD_some] using h

theorem alloc_system {p : Quic.HeapAlloc.Registered.Buffers} {s t : State} {events}
    (run : Quic.HeapAlloc.ARM64.Steps p.entry events s t)
    (image : Quic.HeapAlloc.ARM64.HasImage p.entry s.mem)
    (leases : Quic.HeapAlloc.Registered.Leases p Quic.HeapAlloc.ARM64.image.length 0)
    (scope : ∀ e ∈ events, permitted p Quic.HeapAlloc.ARM64.image.length 0 e) :
    (t.tpidrEl0,t.fpsr) = (s.tpidrEl0,s.fpsr) := by
  induction run with
  | nil => rfl
  | @next s u t i events pc actual rest ih =>
    have fetch := Quic.HeapAlloc.ARM64.fetch_instruction image i
    rw [← pc] at fetch
    have got : u = (Quic.HeapAlloc.ARM64.program p.entry).evalInst
        (Quic.HeapAlloc.ARM64.instructions[i.val]'(by exact i.isLt)) s := by
      cases actual with
      | exec _ decoded =>
        rw [fetch] at decoded
        cases decoded
        rfl
      | halt_unmapped _ unmapped => rw [fetch] at unmapped; contradiction
      | extern ext _ _ => contradiction
      | extern_fault ext _ _ => contradiction
    have step : (u.tpidrEl0,u.fpsr) = (s.tpidrEl0,s.fpsr) := by
      rw [got]
      exact integer_frame _ _ _ (integer_alloc i)
    have change := allocMemory (p := p) (.next pc actual (.nil _)) image leases
      (by intro e h; rcases List.mem_singleton.mp h with rfl; exact scope _ List.mem_cons_self)
    refine Eq.trans (ih (keepAllocator change image ?_) (fun e he => scope _ (List.mem_cons_of_mem _ he))) step
    intro j bound inState
    have textValid : (Region.mk p.entry 232).Valid := leases.valid _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have textInside := offset_in textValid (a := p.entry) (w := 232)
      ⟨Nat.le_refl _,Nat.le_refl _⟩ bound
    rcases inState with ram | pl
    · exact leases.stateApart (Region.mk p.entry 232)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) _ ram textInside
    · exact leases.payloadApart (Region.mk p.entry 232)
        (List.mem_cons_of_mem _ List.mem_cons_self) _ pl textInside

end Quic.OnStreamWrite.ARM64
