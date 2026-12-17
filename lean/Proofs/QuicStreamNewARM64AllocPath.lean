import Proofs.QuicStreamNewARM64Grant
import Proofs.QuicAllocSlotARM64Run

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

theorem alloc_steps (e : Loaded load a) {es : List Quic.AllocSlot.Registered.Event}
    (run : Quic.AllocSlot.ARM64.Steps (buffers a).allocEntry es s t)
    (head : ∀ event rest, es = event :: rest → event.pc = (buffers a).allocEntry → check a .alloc s)
    (tail : ∀ event ∈ es.tail, event.pc ≠ (buffers a).allocEntry) : Runs a (es.map allocation) s t := by
  induction run with
  | nil s => exact .nil s
  | @next s u t i es pc step rest ih =>
    have small : i.val < 24 := i.isLt
    have length := (sizes os (buffers a)).alloc
    refine .cons (part := .alloc) (congrArg some pc)
      (e.geometry.site .alloc (d := 4 * i.val) (by omega)) ⟨step, ?_⟩ ?_ (ih ?_ ?_)
    · apply congrArg allocation
      change Quic.AllocSlot.ARM64.observe _ _ s =
        Quic.AllocSlot.ARM64.observe _ ((s.pc - (buffers a).allocEntry).toNat / 4) s
      rw [pc, site_offset (by omega), Nat.mul_div_cancel_left _ (by decide)]
      rfl
    · intro atEntry
      exact head _ _ rfl (pc.symm.trans atEntry) atEntry
    · intro event xs eq same
      subst es
      exact False.elim (tail event List.mem_cons_self same)
    · intro event mem
      exact tail event (List.mem_of_mem_tail mem)


open Quic.AllocSlot.ARM64 (event scanTrace skipTrace successTrace zeroTrace)

theorem scan_away (p : Quic.AllocSlot.Registered.Public) (i n : Nat) :
    ∀ x ∈ scanTrace p i n, x.pc ≠ p.entry := by
  induction n generalizing i with
  | zero => simp [scanTrace]
  | succ n ih =>
    rw [scanTrace,List.forall_mem_append]
    refine ⟨?_,ih _⟩
    simp [skipTrace,event] <;> bv_omega

theorem alloc_away (p : Quic.AllocSlot.Registered.Public) :
    ∀ x ∈ (Quic.AllocSlot.ARM64.trace p).tail, x.pc ≠ p.entry := by
  unfold Quic.AllocSlot.ARM64.trace
  simp only [List.cons_append,List.nil_append,List.tail_cons,List.forall_mem_cons,List.forall_mem_append]
  refine ⟨?_,?_,scan_away _ _ _,?_⟩
  · simp [event] <;> bv_omega
  · simp [event] <;> bv_omega
  · split
    · simp [event] <;> bv_omega
    · simp only [successTrace,List.forall_mem_append]
      refine ⟨⟨?_,?_⟩,?_⟩
      · simp [event] <;> bv_omega
      · intro x mem
        obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp mem
        revert mem
        simp [zeroTrace,event] <;> rintro h <;> rcases h with rfl|rfl|rfl|rfl <;> simp <;> bv_omega
      · simp [event] <;> bv_omega

end Quic.StreamNew.ARM64
