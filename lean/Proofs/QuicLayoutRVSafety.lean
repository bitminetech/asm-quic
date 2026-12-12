import Proofs.QuicLayoutRVSteps

noncomputable section

namespace Quic.Layout.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline (Region)
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem extentFit {base : Address} {n i width : Nat}
    (extent : (Region.mk base n).Valid) (widthPos : 0 < width) (inBounds : i + width ≤ n)
    (kind : Access) : Fits ⟨base,n⟩ ⟨kind, base + BitVec.ofNat 64 i, width⟩ := by
  change base.toNat + n ≤ 2^64 at extent
  have iSmall : i < 2^64 := by omega
  have noWrap : base.toNat + i < 2^64 := by omega
  unfold Fits
  dsimp only
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt iSmall, Nat.mod_eq_of_lt noWrap]
  omega

private theorem smallerExtent (base : Address) (a b : Nat)
    (valid : (Region.mk base b).Valid) (room : a ≤ b) : (Region.mk base a).Valid :=
  Nat.le_trans (Nat.add_le_add_left room _) valid

theorem fetchFits {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (row : InstructionSite) (bounded : row.offset + 4 ≤ (fetchImage .linuxRV).length)
    (reads writes : List Event) :
    ∀ e ∈ (certifiedObservation entry.context row reads writes).fetch,
      e.kind = .fetch ∧ Fits ⟨(key entry.context).entry, (fetchImage .linuxRV).length⟩ e := by
  intro e member
  change e ∈ fetchEvents (addressAt entry.context row.offset) row.encoding.width at member
  unfold fetchEvents at member
  split at member
  · simp only [List.mem_singleton] at member
    subst e
    exact ⟨rfl, extentFit h.codeExtent (by decide) bounded .fetch⟩
  · simp only [List.mem_append, List.mem_singleton] at member
    rcases member with rfl | top
    · exact ⟨rfl, extentFit h.codeExtent (by decide) (by omega) .fetch⟩
    · split at top
      · simp only [List.mem_singleton] at top
        subst e
        rw [show addressAt entry.context row.offset + 2 =
            entry.context.pc + BitVec.ofNat 64 (row.offset + 2) from addressAt_add _ _ 2]
        exact ⟨rfl, extentFit h.codeExtent (by decide) (by omega) .fetch⟩
      · exact False.elim (List.not_mem_nil top)

def SafeObservation (load : Load .linuxRV) (entry : State) (o : Observation) : Prop :=
  Registered.Footprint .linuxRV (fetchImage .linuxRV) (key entry.context) [o] ∧
  registered.allowedReads load entry [o]

theorem safeObservation {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (row : InstructionSite) (bounded : row.offset + 4 ≤ (fetchImage .linuxRV).length)
    (reads writes : List Event)
    (allowed : ∀ e ∈ reads,
      (∃ i ∈ configOffsets, e.address = entry.context.configPtr + BitVec.ofNat 64 i ∧ e.width = 8) ∨
      (e.address = entry.context.extentPtr ∨ e.address = entry.context.extentPtr + 8) ∧ e.width = 8)
    (readFits : ∀ e ∈ reads, e.kind = .read ∧
      (Fits ⟨entry.context.configPtr, min (key entry.context).configExtent configPrefix⟩ e ∨
       Fits ⟨entry.context.extentPtr, 16⟩ e))
    (writeFits : ∀ e ∈ writes, e.kind = .write ∧
      Fits ⟨entry.context.outputPtr, min (key entry.context).outputExtent resultSize⟩ e) :
    SafeObservation load entry (certifiedObservation entry.context row reads writes) := by
  constructor
  · intro o member
    simp only [List.mem_singleton] at member
    subst o
    refine ⟨fetchFits h row bounded reads writes, ?_, writeFits⟩
    intro e obs
    obtain ⟨kind, fits⟩ := readFits e obs
    exact ⟨kind, fits.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
  · intro o member e obs
    simp only [List.mem_singleton] at member
    subst o
    exact (allowed e obs).elim Or.inl (fun h => Or.inr (Or.inl h))

theorem safeSilent {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (row : InstructionSite) (bounded : row.offset + 4 ≤ (fetchImage .linuxRV).length) :
    SafeObservation load entry (certifiedObservation entry.context row [] []) :=
  safeObservation h row bounded [] [] (by simp) (by simp) (by simp)

theorem safeExtent {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (row : InstructionSite) (bounded : row.offset + 4 ≤ (fetchImage .linuxRV).length)
    (i : Nat) (field : i = 0 ∨ i = 8) :
    SafeObservation load entry (certifiedObservation entry.context row
      [⟨.read, entry.context.extentPtr + BitVec.ofNat 64 i, 8⟩] []) := by
  apply safeObservation h row bounded _ _ ?_ ?_ (by simp)
  · intro e member
    simp only [List.mem_singleton] at member
    subst e
    refine Or.inr ⟨?_, rfl⟩
    rcases field with rfl | rfl
    · exact Or.inl (BitVec.add_zero _)
    · exact Or.inr rfl
  · intro e member
    simp only [List.mem_singleton] at member
    subst e
    exact ⟨rfl, Or.inr (extentFit h.extentExtent (by decide) (by omega) .read)⟩

theorem safeConfig {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (row : InstructionSite) (bounded : row.offset + 4 ≤ (fetchImage .linuxRV).length)
    (i : Nat) (field : i ∈ configOffsets) (accessible : i + 8 ≤ configPrefix)
    (room : configPrefix ≤ (key entry.context).configExtent) :
    SafeObservation load entry (certifiedObservation entry.context row
      [⟨.read, entry.context.configPtr + BitVec.ofNat 64 i, 8⟩] []) := by
  apply safeObservation h row bounded _ _ ?_ ?_ (by simp)
  · intro e member
    simp only [List.mem_singleton] at member
    subst e
    exact Or.inl ⟨i, field, rfl, rfl⟩
  · intro e member
    simp only [List.mem_singleton] at member
    subst e
    exact ⟨rfl, Or.inl ((Nat.min_eq_right room).symm ▸
      extentFit (smallerExtent _ _ _ h.configExtent room) (by decide) accessible .read)⟩

theorem safeStore {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (row : InstructionSite) (bounded : row.offset + 4 ≤ (fetchImage .linuxRV).length)
    (i : Nat) (field : i + 8 ≤ resultSize)
    (room : resultSize ≤ (key entry.context).outputExtent) :
    SafeObservation load entry (certifiedObservation entry.context row []
      [⟨.write, entry.context.outputPtr + BitVec.ofNat 64 i, 8⟩]) := by
  apply safeObservation h row bounded _ _ (by simp) (by simp)
  intro e member
  simp only [List.mem_singleton] at member
  subst e
  exact ⟨rfl, (Nat.min_eq_right room).symm ▸
    extentFit (smallerExtent _ _ _ h.outputExtent room) (by decide) field .write⟩

end Quic.Layout.RISCV64
