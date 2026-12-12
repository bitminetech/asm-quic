import Proofs.QuicRxLimitsRISCV64Scalar
import Proofs.QuicRxLimitsGeometry

set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.RxLimits.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Quic.Baseline (Region)

private theorem observedPC (l : Load .linuxRV) (b : Buffers) (i : Nat) :
    (expectedObservation l b i).pc = address l.actualEntry i := by
  unfold expectedObservation Action.obs
  cases (row i).2 <;> rfl

private theorem observedWidth (l : Load .linuxRV) (b : Buffers) (i : Nat) :
    (expectedObservation l b i).fetchWidth = fetchWidth (address l.actualEntry i) (row i).1 := by
  unfold expectedObservation Action.obs
  cases (row i).2 <;> rfl

private theorem aligned_addr (base : Address) (i : Nat) (h : base.toNat % 4 = 0) :
    (address base i).toNat % 4 = i % 4 := by
  simp only [address, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]
  omega

private theorem width_bounds (i : Nat) (hi : i ∈ sites) :
    0 < (if i % 4 = 0 then 4 else (row i).1) ∧
    i + (if i % 4 = 0 then 4 else (row i).1) ≤ 112 := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem observed_fetch {l s} (h : Loaded l s) (i : Nat) (hi : i ∈ sites) :
    Fits (codeRegion .linuxRV (publicKey l s)) (expectedObservation l s.buffers i).pc
      (expectedObservation l s.buffers i).fetchWidth ∧
    0 < (expectedObservation l s.buffers i).fetchWidth := by
  rw [observedPC, observedWidth, fetchWidth, aligned_addr _ _ h.entryAligned]
  obtain ⟨positive, extent⟩ := width_bounds i hi
  exact ⟨fits_offset _ h.geometry.codeValid extent positive, positive⟩

theorem observed_not_return {l s} (h : Loaded l s) (i : Nat) (hi : i ∈ sites) :
    (expectedObservation l s.buffers i).pc ≠ returnPC l := by
  obtain ⟨fit, positive⟩ := observed_fetch h i hi
  intro same
  apply h.returnOutside
  rw [← same]
  have contained := fits_contains _ h.geometry.codeValid fit (i := 0) positive
  simpa [address] using contained

theorem observed_allowed {l s} (h : Loaded l s) (i : Nat) (hi : i ∈ sites) :
    Allowed .linuxRV (publicKey l s) (expectedObservation l s.buffers i) := by
  let p := publicKey l s
  have g := h.geometry
  have readFit (a : Address) (loc : a ∈ readAddresses s.buffers) :
      Fits p.buffers.streamRegion a 8 ∨ Fits p.buffers.connectionRegion a 8 ∨
      Fits p.buffers.requestRegion a 8 ∨ Fits ⟨p.stack, Quic.Put24.Contract.Profile.linuxRV.stack⟩ a 8 := by
    simp only [readAddresses, List.mem_cons, List.not_mem_nil, or_false] at loc
    rcases loc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl (fits_offset _ g.requestValid (off := 0) (w := 8) (by change _ ≤ 16; decide) (by decide))))
    · exact Or.inr (Or.inr (Or.inl (fits_offset _ g.requestValid (off := 8) (w := 8) (by change _ ≤ 16; decide) (by decide))))
    · exact Or.inl (fits_offset _ g.streamValid (off := 320) (w := 8) (by change _ ≤ 352; decide) (by decide))
    · exact Or.inl (fits_offset _ g.streamValid (off := 328) (w := 8) (by change _ ≤ 352; decide) (by decide))
    · exact Or.inl (fits_offset _ g.streamValid (off := 336) (w := 8) (by change _ ≤ 352; decide) (by decide))
    · exact Or.inr (Or.inl (fits_offset _ g.connectionValid (off := 2128) (w := 8) (by change _ ≤ 2520; decide) (by decide)))
    · exact Or.inr (Or.inl (fits_offset _ g.connectionValid (off := 2136) (w := 8) (by change _ ≤ 2520; decide) (by decide)))
  have writeFit (a : Address) (loc : a ∈ writeAddresses s.buffers) :
      Fits p.buffers.outputRegion a 8 ∨ ∃ r ∈ mutableWords p, Fits r a 8 := by
    simp only [writeAddresses, List.mem_cons, List.not_mem_nil, or_false] at loc
    have one (a : Address) : Fits (Region.mk a 8) a 8 := ⟨Nat.le_refl _, Nat.le_refl _⟩
    change _ ∨ ∃ r ∈ mutableWords p, Fits r a 8
    rcases loc with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨⟨address s.buffers.stream 320, 8⟩, by simp [mutableWords, streamSeenOffset, p, publicKey], one _⟩
    · exact Or.inr ⟨⟨address s.buffers.stream 328, 8⟩, by simp [mutableWords, streamFinalOffset, p, publicKey], one _⟩
    · exact Or.inr ⟨⟨address s.buffers.connection 2136, 8⟩, by simp [mutableWords, connectionSeenOffset, p, publicKey], one _⟩
    · exact Or.inl (one _)
  obtain ⟨fetch, _⟩ := observed_fetch h i hi
  refine ⟨fetch, ?_⟩
  have safe := row_safe s.buffers i hi
  unfold expectedObservation Action.obs
  cases action : (row i).2
  all_goals try rw [action] at safe
  all_goals first | exact ⟨readFit _ safe, trivial⟩ | exact ⟨trivial, writeFit _ safe⟩ | exact ⟨trivial, trivial⟩

private def ArgumentFrame (s t : RAMMachine) : Prop :=
  Gpr.x11.get s = Gpr.x11.get t ∧ Gpr.x12.get s = Gpr.x12.get t ∧ Gpr.x13.get s = Gpr.x13.get t

private theorem scalar_arguments (l : Load .linuxRV) (s : Guest) (t : RAMMachine) (i : Nat)
    (hi : i ∈ sites) : ArgumentFrame t (scalarAt l s t i) := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ArgumentFrame, scalarAt, row, Action.effect, Gpr.get_pc, Gpr.get_next]

private theorem plan_arguments {l s rows t u} (plan : Plan l s rows t u)
    (valid : ∀ i ∈ rows, i ∈ sites) : ArgumentFrame t u := by
  induction rows generalizing t with
  | nil => cases plan; exact ⟨rfl, rfl, rfl⟩
  | cons i rows ih =>
    obtain ⟨_, _, tail⟩ := plan
    obtain ⟨a, b, c⟩ := scalar_arguments l s t i (valid i (by simp))
    obtain ⟨a', b', c'⟩ := ih tail (fun j hj => valid j (by simp [hj]))
    exact ⟨a.trans a', b.trans b', c.trans c'⟩

theorem plan_preserved {l s rows t} (plan : Plan l s rows s.machine t)
    (valid : ∀ i ∈ rows, i ∈ sites) (frame : ProtectedFrame s.footprint s.machine t) :
    preserved s {s with machine := t} := by
  obtain ⟨a, b, c⟩ := plan_arguments plan valid
  intro r pc next x5 x6 x7 x10 x14 x15 x16 x17
  by_cases x11 : r = .x11
  · subst r; exact a
  by_cases x12 : r = .x12
  · subst r; exact b
  by_cases x13 : r = .x13
  · subst r; exact c
  exact frame.1 r (by simp [ScratchRegister, pc, next, x5, x6, x7, x10, x11, x12, x13, x14, x15, x16, x17])

theorem trace_public {l l' : Load .linuxRV} {p p' : Public} (key : p = p')
    (entry : l.actualEntry = l'.actualEntry) : trace l p = trace l' p' := by
  subst p'
  unfold trace
  apply List.map_congr_left
  intro i _
  unfold expectedObservation
  cases (row i).2 <;> simp [Action.obs, event, entry]

end Quic.RxLimits.RISCV64
