import Proofs.QuicHeapAllocRegion
import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline

namespace Quic.HistoryReserve.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}


theorem codeSize (c : Call os) : c.d.b.code os.profile = ⟨c.d.b.entry,468⟩ := by cases os <;> rfl
theorem allocSize (c : Call os) : c.d.b.allocText os.profile = ⟨c.d.b.allocator,226⟩ := by cases os <;> rfl
theorem freeSize (c : Call os) : c.d.b.freeText os.profile = ⟨c.d.b.release,208⟩ := by cases os <;> rfl

abbrev Until (c : Call os) := Prefix (advance c.d.b) (fun s => s.rip = c.d.b.ret)

theorem contains {r : Region} {i : Nat} (valid : r.Valid) (fit : i < r.size) :
    r.Contains (addr r.base i) :=
  HeapAlloc.Registered.offset_in valid (a := r.base) (w := r.size)
    ⟨Nat.le_refl _,Nat.le_refl _⟩ fit

theorem inCode {r : Region} {a : Val} :
    member r.base r.size a = true ↔ r.Contains a := decide_eq_true_iff

theorem away (c : Call os) {r : Region} (mem : r ∈ c.d.b.images os.profile)
    {pc : Val} (hit : r.Contains pc) : pc ≠ c.d.b.ret :=
  fun eq => c.d.valid.returnPC r mem (eq ▸ hit)

theorem allocSite : HeapAlloc.X86_64.sites.all (fun i => decide (i < 226)) = true := by decide +kernel
theorem freeSite : HeapFree.X86_64.sites.all (fun i => decide (i < 208)) = true := by decide +kernel

theorem allocPath (c : Call os) {es}
    (run : HeapAlloc.X86_64.Steps c.d.b.allocator es s t) : Until c s t := by
  have mem : c.d.b.allocText os.profile ∈ c.d.b.images os.profile :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have valid := (c.d.valid.loaded _ (List.mem_cons_of_mem _ mem)).1
  have sep := (List.pairwise_cons.mp c.d.valid.distinct).1 _
    (List.mem_cons_self : c.d.b.allocText os.profile ∈ _)
  induction run with
  | nil => exact .done _
  | @next s t off ins tail site pc live fetched rest ih =>
    have hit : (c.d.b.allocText os.profile).Contains s.rip := by
      rw [pc]
      exact contains valid (by rw [allocSize];exact of_decide_eq_true (List.all_eq_true.mp allocSite _ site))
    have yes := inCode.mpr hit
    have no : ¬ member (c.d.b.code os.profile).base (c.d.b.code os.profile).size s.rip = true :=
      fun x => sep _ (inCode.mp x) hit
    rw [codeSize] at no
    rw [allocSize] at yes
    refine .next (away c mem hit) ?_ ih
    simp only [advance,live,Option.isSome_none,Bool.false_eq_true,if_false,if_neg no,yes,if_true,fetched,Option.map_some]

theorem freePath (c : Call os) {es}
    (run : HeapFree.X86_64.Steps c.d.b.release es s t) : Until c s t := by
  have mem : c.d.b.freeText os.profile ∈ c.d.b.images os.profile :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have valid := (c.d.valid.loaded _ (List.mem_cons_of_mem _ mem)).1
  have sep := (List.pairwise_cons.mp c.d.valid.distinct).1 _
    (List.mem_cons_of_mem _ (List.mem_cons_self : c.d.b.freeText os.profile ∈ _))
  have apart := (List.pairwise_cons.mp (List.pairwise_cons.mp c.d.valid.distinct).2).1 _
    (List.mem_cons_self : c.d.b.freeText os.profile ∈ _)
  induction run with
  | nil => exact .done _
  | @next s t off ins tail site pc live fetched rest ih =>
    have hit : (c.d.b.freeText os.profile).Contains s.rip := by
      rw [pc]
      exact contains valid (by rw [freeSize];exact of_decide_eq_true (List.all_eq_true.mp freeSite _ site))
    have yes := inCode.mpr hit
    have no : ¬ member (c.d.b.code os.profile).base (c.d.b.code os.profile).size s.rip = true :=
      fun x => sep _ (inCode.mp x) hit
    have other : ¬ member (c.d.b.allocText os.profile).base (c.d.b.allocText os.profile).size s.rip = true :=
      fun x => apart _ (inCode.mp x) hit
    rw [allocSize] at other
    rw [codeSize] at no
    rw [freeSize] at yes
    refine .next (away c mem hit) ?_ ih
    simp only [advance,live,Option.isSome_none,Bool.false_eq_true,if_false,if_neg no,if_neg other,yes,if_true,fetched,Option.map_some]

theorem Route.first {es} (run : Route c s es t) : Until c s t := by
  induction run with
  | done => exact .done _
  | @one s i pc live load _ =>
    have hit : (c.d.b.code os.profile).Contains s.rip := by
      rw [codeSize]
      exact inCode.mp pc
    refine .next (away c List.mem_cons_self hit) ?_ (.done _)
    simp only [advance,live,Option.isSome_none,Bool.false_eq_true,if_false,pc,if_true,load,Option.map_some]
  | allocate _ _ steps _ _ => exact allocPath c steps
  | release _ _ steps _ _ => exact freePath c steps
  | append _ _ ih jh => exact ih.trans jh

end Quic.HistoryReserve.X86_64
