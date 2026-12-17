import Proofs.QuicStreamNewRISCV64Grant
import Proofs.QuicAllocSlotRISCV64Run

noncomputable section
namespace Quic.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

theorem alloc_steps (e : Loaded load a) {es : List Quic.AllocSlot.Registered.Event}
    (run : Quic.AllocSlot.RISCV64.Steps (buffers a).allocEntry es s t)
    (head : ∀ event rest, es = event :: rest → event.pc = (buffers a).allocEntry → check a .alloc s)
    (tail : ∀ event ∈ es.tail, event.pc ≠ (buffers a).allocEntry) : Runs a (es.map allocation) s t := by
  induction run with
  | nil s => exact .nil s
  | @next s u t off es site pc step rest ih =>
    have small : off < 100 := by
      have h : ∀ j ∈ Quic.AllocSlot.RISCV64.sites, j < 100 := by decide +kernel
      exact h off site
    refine .cons (part := .alloc) pc (e.geometry.site .alloc (d := off)
      (by change off < 100; omega)) ⟨step,_,pc,?_⟩ ?_ (ih ?_ ?_)
    · apply congrArg allocation
      change Quic.AllocSlot.RISCV64.observe _ off s =
        Quic.AllocSlot.RISCV64.observe _ (((buffers a).allocEntry + BitVec.ofNat 64 off -
          (buffers a).allocEntry).toNat) s
      rw [site_offset (by omega)]
    · intro atEntry
      exact head _ _ rfl (Option.some.inj (pc.symm.trans atEntry)) atEntry
    · intro event xs eq same
      subst es
      exact False.elim (tail event List.mem_cons_self same)
    · intro event mem
      exact tail event (List.mem_of_mem_tail mem)


open Quic.AllocSlot.RISCV64 (event scanTrace skipTrace successTrace zeroTrace)

theorem scan_away (p : Quic.AllocSlot.Registered.Public) (i n : Nat) :
    ∀ x ∈ scanTrace p i n, x.pc ≠ p.entry := by
  induction n generalizing i with
  | zero => simp [scanTrace]
  | succ n ih =>
    rw [scanTrace,List.forall_mem_append]
    refine ⟨?_,ih _⟩
    simp [skipTrace,event] <;> bv_omega

theorem alloc_away (p : Quic.AllocSlot.Registered.Public) :
    ∀ x ∈ (Quic.AllocSlot.RISCV64.trace p).tail, x.pc ≠ p.entry := by
  unfold Quic.AllocSlot.RISCV64.trace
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
        simp [zeroTrace,event] <;> rintro h <;> rcases h with rfl|rfl|rfl|rfl|rfl <;> simp <;> bv_omega
      · simp [event] <;> bv_omega

end Quic.StreamNew.RISCV64
