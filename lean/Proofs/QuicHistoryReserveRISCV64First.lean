import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveRISCV64Decode
import Proofs.QuicHistoryReserveRISCV64Partition
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHeapAllocRegion

noncomputable section
namespace Quic.HistoryReserve.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

theorem allocSite : HeapAlloc.RISCV64.sites.all (fun i => decide (i < 232)) = true := by decide +kernel
theorem freeSite : HeapFree.RISCV64.sites.all (fun i => decide (i < 196)) = true := by decide +kernel
theorem callerSite : Linked.rvOffsets.all (fun i => decide (i < 348)) = true := by decide +kernel

private theorem bindSome {α β : Type} (a : α) (f : α → Option β) :
    (some a >>= f) = f a := rfl

abbrev Until (c : Call) := Prefix (advance c.g.d.b) (fun s => s.regs.get? .PC = some c.g.d.b.ret)

theorem codeSize (c : Call) : c.g.d.b.code .linuxRV = ⟨c.g.d.b.entry,350⟩ := by rfl
theorem allocSize (c : Call) : c.g.d.b.allocText .linuxRV = ⟨c.g.d.b.allocator,232⟩ := by rfl
theorem freeSize (c : Call) : c.g.d.b.freeText .linuxRV = ⟨c.g.d.b.release,196⟩ := by rfl
theorem contains {r : Region} {i : Nat} (valid : r.Valid) (fit : i < r.size) :
    r.Contains (Offset r.base i) :=
  HeapAlloc.Registered.offset_in valid (a := r.base) (w := r.size)
    ⟨Nat.le_refl _,Nat.le_refl _⟩ fit

theorem inCode {r : Region} {a : Address} :
    member r.base r.size a = true ↔ r.Contains a := decide_eq_true_iff

theorem away (c : Call) {r : Region} (mem : r ∈ c.g.d.b.images .linuxRV)
    {pc : Address} (hit : r.Contains pc) : pc ≠ c.g.d.b.ret :=
  fun eq => c.g.d.valid.returnPC r mem (eq ▸ hit)

theorem allocPath (c : Call) {es}
    (run : HeapAlloc.RISCV64.Steps c.g.d.b.allocator es s t) : Until c s t := by
  have mem : c.g.d.b.allocText .linuxRV ∈ c.g.d.b.images .linuxRV :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have valid := (c.g.d.valid.loaded _ (List.mem_cons_of_mem _ mem)).1
  have sep := (List.pairwise_cons.mp c.g.d.valid.distinct).1 _
    (List.mem_cons_self : c.g.d.b.allocText .linuxRV ∈ _)
  induction run with
  | nil => exact .done _
  | @next s u t off tail site pc executed rest ih =>
    have hit : (c.g.d.b.allocText .linuxRV).Contains (Offset c.g.d.b.allocator off) := by
      exact contains valid (by rw [allocSize];exact of_decide_eq_true (List.all_eq_true.mp allocSite _ site))
    have yes := inCode.mpr hit
    have no : ¬ member (c.g.d.b.code .linuxRV).base (c.g.d.b.code .linuxRV).size (Offset c.g.d.b.allocator off) = true :=
      fun x => sep _ (inCode.mp x) hit
    rw [codeSize] at no
    replace no : ¬ member c.g.d.b.entry 348 (Offset c.g.d.b.allocator off) = true := by
      simp only [member,decide_eq_true_eq] at *
      omega
    unfold Offset at *
    rw [allocSize] at yes
    refine .next (fun eq => away c mem hit (Option.some.inj (pc.symm.trans eq))) ?_ ih
    simp only [advance,pc,bindSome,selectRetire,if_neg no,yes,if_true,executed]

theorem freePath (c : Call) {es}
    (run : HeapFree.RISCV64.Steps c.g.d.b.release es s t) : Until c s t := by
  have mem : c.g.d.b.freeText .linuxRV ∈ c.g.d.b.images .linuxRV :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have valid := (c.g.d.valid.loaded _ (List.mem_cons_of_mem _ mem)).1
  have sep := (List.pairwise_cons.mp c.g.d.valid.distinct).1 _
    (List.mem_cons_of_mem _ (List.mem_cons_self : c.g.d.b.freeText .linuxRV ∈ _))
  have apart := (List.pairwise_cons.mp (List.pairwise_cons.mp c.g.d.valid.distinct).2).1 _
    (List.mem_cons_self : c.g.d.b.freeText .linuxRV ∈ _)
  induction run with
  | nil => exact .done _
  | @next s u t off tail site pc executed rest ih =>
    have hit : (c.g.d.b.freeText .linuxRV).Contains (Offset c.g.d.b.release off) := by
      exact contains valid (by rw [freeSize];exact of_decide_eq_true (List.all_eq_true.mp freeSite _ site))
    have yes := inCode.mpr hit
    have no : ¬ member (c.g.d.b.code .linuxRV).base (c.g.d.b.code .linuxRV).size (Offset c.g.d.b.release off) = true :=
      fun x => sep _ (inCode.mp x) hit
    have other : ¬ member (c.g.d.b.allocText .linuxRV).base (c.g.d.b.allocText .linuxRV).size (Offset c.g.d.b.release off) = true :=
      fun x => apart _ (inCode.mp x) hit
    rw [allocSize] at other
    rw [codeSize] at no
    replace no : ¬ member c.g.d.b.entry 348 (Offset c.g.d.b.release off) = true := by
      simp only [member,decide_eq_true_eq] at *
      omega
    unfold Offset at *
    rw [freeSize] at yes
    refine .next (fun eq => away c mem hit (Option.some.inj (pc.symm.trans eq))) ?_ ih
    simp only [advance,pc,bindSome,selectRetire,if_neg no,if_neg other,yes,if_true,executed]

theorem Route.first {es} (run : Route c s es t) : Until c s t := by
  induction run with
  | done => exact .done _
  | @one s t off site pc executed _ =>
    have valid := (c.g.d.valid.loaded _ (List.mem_cons_of_mem _ (List.mem_cons_self :
      c.g.d.b.code .linuxRV ∈ c.g.d.b.images .linuxRV))).1
    have hit : (c.g.d.b.code .linuxRV).Contains (Offset c.g.d.b.entry off) :=
      contains valid (by rw [codeSize];exact Nat.lt_trans (of_decide_eq_true (List.all_eq_true.mp callerSite _ site)) (by decide : 348 < 350))
    have yes : member c.g.d.b.entry 348 (Offset c.g.d.b.entry off) = true := by
      apply inCode (r := ⟨c.g.d.b.entry,348⟩) |>.mpr
      rw [codeSize] at valid
      exact contains (r := ⟨c.g.d.b.entry,348⟩) (by unfold Region.Valid at *; simp at valid ⊢; omega)
        (of_decide_eq_true (List.all_eq_true.mp callerSite _ site))
    refine .next (fun eq => away c List.mem_cons_self hit (Option.some.inj (pc.symm.trans eq))) ?_ (.done _)
    simp only [advance,pc,bindSome,selectRetire,yes,if_true,executed]
  | allocate _ _ _ steps _ _ => exact allocPath c steps
  | release _ _ _ steps _ _ => exact freePath c steps
  | append _ _ ih jh => exact ih.trans jh

end Quic.HistoryReserve.RVBody
