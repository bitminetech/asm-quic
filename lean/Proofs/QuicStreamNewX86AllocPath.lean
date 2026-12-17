import Proofs.QuicStreamNewX86Grant
import Proofs.QuicAllocSlotX86Run

namespace Quic.StreamNew.X86_64

open X86
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

theorem alloc_steps (e : Loaded load a) {es : List Quic.AllocSlot.Registered.Event}
    (run : Quic.AllocSlot.X86_64.Steps (buffers a).allocEntry es s t)
    (head : ∀ event rest, es = event :: rest → event.pc = (buffers a).allocEntry → check a .alloc s)
    (tail : ∀ event ∈ es.tail, event.pc ≠ (buffers a).allocEntry) : Runs a (es.map allocation) s t := by
  induction run with
  | nil s => exact .nil s
  | @next s t off ins es site pc live fetch rest ih =>
    have small : off < 78 := by
      have h : ∀ j ∈ Quic.AllocSlot.X86_64.sites, j < 78 := by decide +kernel
      exact h off site
    have length := (sizes os (buffers a)).alloc
    refine .cons (part := .alloc) (congrArg some pc)
      (e.geometry.site .alloc (d := off) (by omega)) ⟨live,ins,fetch,?_,rfl⟩ ?_ (ih ?_ ?_)
    · apply congrArg allocation
      change Quic.AllocSlot.X86_64.observe _ _ s =
        Quic.AllocSlot.X86_64.observe _ (s.rip - (buffers a).allocEntry).toNat s
      rw [pc]
      unfold Quic.AllocSlot.X86_64.addr
      rw [site_offset (by omega)]
      rfl
    · intro atEntry
      exact head _ _ rfl (pc.symm.trans atEntry) atEntry
    · intro event xs eq same
      subst es
      exact False.elim (tail event List.mem_cons_self same)
    · intro event mem
      exact tail event (List.mem_of_mem_tail mem)


open Quic.AllocSlot.X86_64 (event scanTrace skipTrace successTrace zeroTrace)

theorem scan_away (p : Quic.AllocSlot.Registered.Public) (i n : Nat) :
    ∀ x ∈ scanTrace p i n, x.pc ≠ p.entry := by
  induction n generalizing i with
  | zero => simp [scanTrace]
  | succ n ih =>
    rw [scanTrace,List.forall_mem_append]
    refine ⟨?_,ih _⟩
    simp [skipTrace,event,Quic.AllocSlot.X86_64.addr] <;> bv_omega

theorem alloc_away (p : Quic.AllocSlot.Registered.Public) :
    ∀ x ∈ (Quic.AllocSlot.X86_64.trace p).tail, x.pc ≠ p.entry := by
  unfold Quic.AllocSlot.X86_64.trace
  simp only [List.cons_append,List.nil_append,List.tail_cons,List.forall_mem_cons,List.forall_mem_append]
  refine ⟨?_,?_,scan_away _ _ _,?_⟩
  · simp [event,Quic.AllocSlot.X86_64.addr] <;> bv_omega
  · simp [event,Quic.AllocSlot.X86_64.addr] <;> bv_omega
  · split
    · simp [event,Quic.AllocSlot.X86_64.addr] <;> bv_omega
    · simp only [successTrace,List.forall_mem_append]
      refine ⟨⟨?_,?_⟩,?_⟩
      · simp [event,Quic.AllocSlot.X86_64.addr] <;> bv_omega
      · intro x mem
        obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp mem
        revert mem
        simp [zeroTrace,event,Quic.AllocSlot.X86_64.addr] <;> rintro h <;> rcases h with rfl|rfl|rfl|rfl <;> simp <;> bv_omega
      · simp [event,Quic.AllocSlot.X86_64.addr] <;> bv_omega

end Quic.StreamNew.X86_64
