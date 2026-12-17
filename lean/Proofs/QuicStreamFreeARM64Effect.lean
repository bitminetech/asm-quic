import Proofs.QuicStreamFreeARM64Entry
import Proofs.QuicStreamFreeResult
import Proofs.QuicStreamDropARM64Release
import Proofs.QuicStreamFreeARM64Fetch
import Proofs.QuicStreamFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.ARM64

open Arm64
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.HeapFree.Registered (returnPC)
open Quic.HeapFree (allocatedBlock after)
open Quic.StreamDropRx (viewHeap viewAfter)
open Quic.HeapAlloc (Heap Block)

theorem callee_exec {os : OS} {load : Load os.profile} {a : Quic.HeapFree.ARM64.Invocation}
    (entry : Quic.HeapFree.ARM64.LoadedEntry load a) (b : Block)
    (pick : allocatedBlock a.heap (Quic.HeapFree.Registered.offsetWord (bytes a.initial.mem)
      (Quic.HeapFree.ARM64.buffers load.actualEntry a)) = some b) :
    let p := Quic.HeapFree.ARM64.buffers load.actualEntry a
    ∃ t, Quic.HeapFree.ARM64.Steps load.actualEntry
      (Quic.HeapFree.ARM64.releaseTrace p a.heap b) a.initial t ∧
      t.pc = returnPC load ∧ t.sp = a.initial.sp ∧ t.status = .Running ∧
      (∀ j : BitVec 5, 18 ≤ j.toNat → t.regs.read j = a.initial.regs.read j) ∧
      t.vregs = a.initial.vregs ∧
      bytes t.mem = Quic.HeapFree.Registered.outputBytes (bytes a.initial.mem) p a.heap := by
  cases os
  · obtain ⟨t, path, abi, _, result⟩ := Quic.HeapFree.ARM64.release_execution (os := .linux) entry b pick
    exact ⟨t, path.1, path.2, abi.2.1, abi.2.2.1, abi.2.2.2.1, abi.2.2.2.2, result⟩
  · obtain ⟨t, path, abi, _, result⟩ := Quic.HeapFree.ARM64.release_execution (os := .windows) entry b pick
    exact ⟨t, path.1, path.2, abi.2.1, abi.2.2.1, abi.2.2.2.1, abi.2.2.2.2, result⟩
  · obtain ⟨t, path, abi, _, result⟩ := Quic.HeapFree.ARM64.release_execution (os := .macos) entry b pick
    exact ⟨t, path.1, path.2, abi.2.1, abi.2.2.1, abi.2.2.2.1, abi.2.2.2.2, result⟩

set_option linter.unusedSimpArgs false

private def integerOp : Instr → Bool
  | .str _ _ _ | .ldr _ _ _ _ _ | .cbz _ _ _ _ | .addSubShift _ _ _ _ _ _ _ | .addSubImm _ _ _ _ _ _
  | .dataProc1 _ _ _ _ | .dataProc2 _ _ _ _ _ | .moveWide _ _ _ _ _ | .bCond _ _ |
    .logicalShift _ _ _ _ _ _ _ | .b _ | .condSelect _ _ _ _ _ _ | .ret _ => true
  | _ => false

private theorem integer_frame (base : Address) (s : State) (ins : Instr) (known : integerOp ins = true) :
    let u := (Quic.HeapFree.ARM64.program base).evalInst ins s
    (u.tpidrEl0,u.fpsr) = (s.tpidrEl0,s.fpsr) := by
  cases ins <;> simp only [integerOp, Bool.false_eq_true] at known
  all_goals simp only [Program.evalInst, execInstWithSvc,
    execLdr, execStr, execAddSubImm, execAddSubShift, execMoveWide, execDataProc1, execDataProc2,
    execLogicalShift, execCondSelect, execInst, evalAddSub, State.setMem,
    State.setStatus, State.writeReg, State.writeReg64, State.setPState, State.advancePC,
    State.setPC]
  all_goals try rfl
  all_goals (repeat' split <;> try rfl)

private theorem integer_heap (i : Fin Quic.HeapFree.ARM64.words.length) :
    integerOp (Quic.HeapFree.ARM64.instructions[i.val]'(by exact i.isLt)) = true := by
  have checked : ∀ j ∈ List.range 60, integerOp Quic.HeapFree.ARM64.instructions[j]! = true :=
    by decide +kernel
  have h := checked i.val (List.mem_range.mpr i.isLt)
  simpa only [List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i.val < Quic.HeapFree.ARM64.instructions.length from i.isLt),
    Option.getD_some] using h

open Quic.HeapFree.Registered (permitted)
theorem callee_system {p : Quic.HeapFree.Registered.Buffers} {s t : State} {events}
    (run : Quic.HeapFree.ARM64.Steps p.entry events s t)
    (image : Quic.HeapFree.ARM64.HasImage p.entry s.mem)
    (leases : Quic.HeapFree.Registered.Leases p Quic.HeapFree.ARM64.image.length 0)
    (scope : ∀ e ∈ events, permitted p Quic.HeapFree.ARM64.image.length 0 e) :
    (t.tpidrEl0,t.fpsr) = (s.tpidrEl0,s.fpsr) := by
  induction run with
  | nil => rfl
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
    have now : (u.tpidrEl0,u.fpsr) = (s.tpidrEl0,s.fpsr) := by
      rw [got]
      exact integer_frame _ _ _ (integer_heap i)
    have frame := Quic.StreamDrop.ARM64.callee_memory (p := p)
      (.next pc actual (.nil u)) image leases (by
        intro e he
        rcases List.mem_singleton.mp he with rfl
        exact scope _ List.mem_cons_self)
    refine Eq.trans (ih (frame.callee image ?_) (fun e he => scope _ (List.mem_cons_of_mem _ he))) now
    intro j bound inState
    have valid : (Region.mk p.entry 240).Valid := leases.valid _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hit := Quic.HeapAlloc.Registered.offset_in valid (a := p.entry) (w := 240)
      ⟨Nat.le_refl _,Nat.le_refl _⟩ bound
    exact leases.stateApart (Region.mk p.entry 240)
      (List.mem_cons_of_mem _ List.mem_cons_self) _ inState hit

theorem callee_check {rx : Bool} {child : Quic.HeapFree.ARM64.Invocation}
    (h : Quic.HeapFree.ARM64.LoadedEntry (a.calls.release rx) child)
    (initial : child.initial = s) (extent : child.extent = a.extent) :
    check a .heap s := by
  intro _
  refine ⟨child,initial,extent,?_⟩
  cases rx
  · exact Or.inl h
  · exact Or.inr h

end Quic.StreamFree.ARM64
