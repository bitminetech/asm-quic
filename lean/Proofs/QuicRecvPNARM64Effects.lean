import Proofs.QuicRecvPNARM64Run

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr retPC)

set_option maxRecDepth 20000

def WrapperWrites (s : Guest) (a : Address) : Prop :=
  HelperWrites s.layout.space.base a ∨ a = s.layout.seen.base ∨
    a = addr (s.machine.sp - 112) 96 ∨ a = addr (s.machine.sp - 112) 104

inductive Updates (s : Guest) : Memory → Memory → Prop where
  | nil (m : Memory) : Updates s m m
  | store {m n : Memory} (prior : Updates s m n) (a : Address) (v : Word)
      (allowed : WrapperWrites s a) : Updates s m (n.write64 a v)

theorem Updates.trans {s : Guest} {m n r : Memory} (a : Updates s m n)
    (b : Updates s n r) : Updates s m r := by
  induction b with
  | nil => exact a
  | store _ p v within step => exact .store step p v within

theorem Updates.readable {s : Guest} {m n : Memory} (upd : Updates s m n) (a : Address)
    (allow : m.canRead a 8 = true) : n.canRead a 8 = true := by
  induction upd with
  | nil => exact allow
  | store _ _ _ _ prior => exact write64CanRead _ _ _ _ _ prior

theorem Updates.writable {s : Guest} {m n : Memory} (upd : Updates s m n) (a : Address) :
    n.canWrite a 8 = m.canWrite a 8 := by
  induction upd with
  | nil => rfl
  | store _ _ _ _ prior => simpa only [Memory.canWrite, write64Permissions] using prior

theorem seenApartFrame {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s) :
    ∀ i < 8, ∀ j < 112, addr s.layout.seen.base i ≠ addr (s.machine.sp - 112) j := by
  apply frameApart loaded (r := s.layout.seen) _ _ _ (loaded.geom.valid _ (by simp))
  · have rest := (List.pairwise_cons.mp loaded.geom.separate).2
    have rest := (List.pairwise_cons.mp rest).2
    exact (List.pairwise_cons.mp rest).1 _ (by simp)
  · change s.layout.seen.base.toNat ≤ s.layout.seen.base.toNat ∧
      s.layout.seen.base.toNat + 8 ≤ s.layout.seen.base.toNat + s.layout.seen.size
    have bound := loaded.geom.extent.2.2
    omega

theorem Updates.preserveSavedWord {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {m n : Memory} (upd : Updates s m n) (i : Nat) (hi : i < 12) :
    n.read64 (addr (s.machine.sp - 112) (8*i)) = m.read64 (addr (s.machine.sp - 112) (8*i)) := by
  induction upd with
  | nil => rfl
  | store _ a v within prior =>
    rw [wordOutsideWrite64]
    · exact prior
    · rcases within with space | seen | index | packet
      · intro k hk j hj same
        rw [adjacentAdd] at same
        exact spaceApartFrame loaded _ (helperWriteFits loaded.geom space) j hj (8*i+k)
          (by omega) same.symm
      · rw [seen]
        intro k hk j hj same
        rw [adjacentAdd] at same
        exact seenApartFrame loaded j hj (8*i+k) (by omega) same.symm
      · rw [index]
        exact differentFrameWords _ (b := 12) (by omega) (by omega) (by decide)
      · rw [packet]
        exact differentFrameWords _ (b := 13) (by omega) (by omega) (by decide)

theorem Updates.keepImage {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {m n : Memory} (upd : Updates s m n) {base : Address} {code : Linked.Code}
    (member : (⟨base, code.bytes.length⟩ : Region) ∈ codeRegions l) (image : HasImage base code m) :
    HasImage base code n := by
  induction upd with
  | nil => exact image
  | store _ a v within prior =>
    apply write64KeepsImage prior v
    intro i hi j hj
    rcases within with space | seen | index | packet
    · exact (helperWriteDisjoint loaded.geom space member j hj i hi).symm
    · rw [seen]
      have rest := (List.pairwise_cons.mp loaded.geom.separate).2
      have rest := (List.pairwise_cons.mp rest).2
      have separate := (List.pairwise_cons.mp rest).1 (⟨base, code.bytes.length⟩ : Region) (by simp [member])
      intro eq
      apply separate (addr s.layout.seen.base j)
      · exact regionAt (loaded.geom.valid _ (by simp)) (by have bound := loaded.geom.extent.2.2; omega)
      · exact eq ▸ regionAt (codeValid loaded.geom _ member) hi
    · rw [index]
      have fp : s.machine.sp - 112 = (localStack os.profile s.machine.sp).base := by
        simp [localStack, stackRegion, frameBytes]
      rw [fp, adjacentAdd]
      exact stackByteApart loaded.geom member (off := 96) (width := 8) (by rw [frameBytes]; decide) hi j hj
    · rw [packet]
      have fp : s.machine.sp - 112 = (localStack os.profile s.machine.sp).base := by
        simp [localStack, stackRegion, frameBytes]
      rw [fp, adjacentAdd]
      exact stackByteApart loaded.geom member (off := 104) (width := 8) (by rw [frameBytes]; decide) hi j hj

theorem Updates.returnFrame {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {t : State}
    (updates : Updates s (frameSavedMemory s.machine) t.mem)
    (atFrame : t.sp = (localStack os.profile s.machine.sp).base) :
    RestoreReadable t ∧ t.mem.read64 (t.sp + 8#64) = retPC l := by
  have fp : (localStack os.profile s.machine.sp).base = s.machine.sp - 112 := by
    simp [localStack, stackRegion, frameBytes]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change (t.sp &&& 15#64 == 0#64) = true
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_toNat_eq
    change t.sp.toNat &&& 15 = 0
    rw [Nat.and_two_pow_sub_one_eq_mod t.sp.toNat 4, atFrame]
    exact frameAligned loaded
  · intro i hi
    rw [atFrame]
    exact updates.readable _ (frameSavedCanRead _ _ (frameReadable loaded (off := 8*i) (by omega)))
  · rw [atFrame, fp]
    exact (updates.preserveSavedWord loaded 1 (by decide)).trans
      ((savedRegisterWord s.machine 1 (by decide)).trans loaded.link)

theorem Updates.helperStore {g : Guest} {m n : Memory} (prior : Updates g m n)
    {a : Address} (good : HelperWrites g.layout.space.base a) (v : Word) :
    Updates g m (n.write64 a v) := .store prior a v (Or.inl good)

theorem Updates.slotStore {g : Guest} {m n : Memory} (prior : Updates g m n)
    {i : Nat} (bound : i < 12) (off : Word) (aligned : off = 0 ∨ off = 8) (v : Word) :
    Updates g m (n.write64 (Quic.RangeInsert.ARM64.rangeAddr g.layout.space.base i + off) v) :=
  prior.helperStore (Or.inr ⟨i, bound, off, aligned, rfl⟩) v

theorem Updates.slotStoreLow {g : Guest} {m n : Memory} (prior : Updates g m n)
    {i : Nat} (bound : i < 12) (v : Word) :
    Updates g m (n.write64 (Quic.RangeInsert.ARM64.rangeAddr g.layout.space.base i) v) := by
  have h := prior.slotStore bound 0#64 (Or.inl rfl) v
  rwa [BitVec.add_zero] at h

theorem Updates.slotStoreHigh {g : Guest} {m n : Memory} (prior : Updates g m n)
    {i : Nat} (bound : i < 12) (v : Word) :
    Updates g m (n.write64 (Quic.RangeInsert.ARM64.rangeAddr g.layout.space.base i + 8) v) :=
  prior.slotStore bound 8#64 (Or.inr rfl) v

private theorem insertCopies (g : Guest) (initial m : Memory) (prior : Updates g initial m)
    (cursor fuel : Nat) (bound : cursor < 12) :
    Updates g initial (Quic.RangeInsert.ARM64.copyRanges g.layout.space.base cursor m fuel) := by
  induction fuel generalizing cursor m with
  | zero => exact prior
  | succ fuel ih =>
    apply ih _ _ _ (by omega)
    unfold Quic.RangeInsert.ARM64.copyRange
    exact (prior.slotStoreLow bound _).slotStoreHigh bound _

private theorem removeCopies (g : Guest) (initial m : Memory) (prior : Updates g initial m)
    (cursor fuel : Nat) (bound : cursor + fuel < 12) :
    Updates g initial (Quic.RangeRemove.ARM64.copyRanges g.layout.space.base cursor m fuel) := by
  induction fuel generalizing cursor m with
  | zero => exact prior
  | succ fuel ih =>
    apply ih _ _ _ (by omega)
    unfold Quic.RangeRemove.ARM64.copyRange
    have small : cursor < 12 := by omega
    exact (prior.slotStoreLow small _).slotStoreHigh small _

theorem Updates.insertMemory {g : Guest} {initial : Memory} {s : State}
    (prior : Updates g initial s.mem) (space : w s 0 = g.layout.space.base) :
    Updates g initial (Quic.RangeInsert.ARM64.callMemory s) := by
  unfold Quic.RangeInsert.ARM64.callMemory
  split
  · rename_i active
    change Quic.RangeInsert.ARM64.w s 0 = g.layout.space.base at space
    rw [space]
    have hcount := active.1
    have cursor : (Quic.RangeInsert.ARM64.adjustedCount s).toNat < 12 := by
      unfold Quic.RangeInsert.ARM64.adjustedCount
      split
      · assumption
      · rename_i h
        have eq : (Quic.RangeInsert.ARM64.entryCount s).toNat = 12 := by omega
        have ww : Quic.RangeInsert.ARM64.entryCount s = 12#64 := BitVec.eq_of_toNat_eq eq
        rw [ww]
        decide
    have after := insertCopies g _ _ prior _
      ((Quic.RangeInsert.ARM64.adjustedCount s).toNat - (Quic.RangeInsert.ARM64.entryIndex s).toNat) cursor
    exact ((after.slotStoreLow active.2.2 _).slotStoreHigh active.2.2 _).helperStore (Or.inl rfl) _
  · exact prior

theorem Updates.removeMemory {g : Guest} {initial : Memory} {s : State}
    (prior : Updates g initial s.mem) (space : w s 0 = g.layout.space.base) :
    Updates g initial (Quic.RangeRemove.ARM64.callMemory s) := by
  unfold Quic.RangeRemove.ARM64.callMemory
  dsimp only
  split
  · rename_i active
    change s.readReg64 (.gpr 0) = g.layout.space.base at space
    rw [space]
    have count := active.1
    have index := active.2
    have after := removeCopies g _ _ prior (Quic.RangeRemove.ARM64.index s).toNat
      ((Quic.RangeRemove.ARM64.count s).toNat - 1 - (Quic.RangeRemove.ARM64.index s).toNat) (by omega)
    exact after.helperStore (Or.inl rfl) _
  · exact prior

private theorem frameSavedCanWrite (s : State) (a : Address) :
    (frameSavedMemory s).canWrite a 8 = s.mem.canWrite a 8 := by
  have keeps (mem : Memory) (base : Address) (steps : List (Nat × Word)) :
      (writeFrame base mem steps).canWrite a 8 = mem.canWrite a 8 := by
    induction steps generalizing mem with
    | nil => rfl
    | cons x xs step =>
      change (writeFrame base (mem.write64 (addr base x.1) x.2) xs).canWrite a 8 = _
      rw [step]
      simp only [Memory.canWrite, write64Permissions]
  exact keeps _ _ (frameSaveWords s)

theorem Updates.frameReady {os : OS} {l : Load os.profile} {s : Guest} {t : State}
    (loaded : Loaded os l s) (updates : Updates s (frameSavedMemory s.machine) t.mem)
    (atFrame : t.sp = (localStack os.profile s.machine.sp).base) (live : t.status = .Running) :
    FrameReady l s t := by
  let recv : Region := ⟨l.actualEntry, (Linked.recvCode os.profile).bytes.length⟩
  have member : recv ∈ codeRegions l := by simp [recv, codeRegions]
  have original := frameSavedImage loaded _ _ member loaded.recvText
  have image := updates.keepImage loaded member original
  refine ⟨⟨image, live, (loadedReady loaded).2.2⟩, atFrame, ?_⟩
  intro a
  rw [updates.writable, frameSavedCanWrite]

theorem Updates.helperArgs {os : OS} {l : Load os.profile} {s : Guest} {t : State}
    (loaded : Loaded os l s) (updates : Updates s (frameSavedMemory s.machine) t.mem)
    (stateArg : t.readReg64 .x0 = s.layout.space.base) (index : t.readReg64 .x1 = addr (s.machine.sp - 112) 96) :
    LeafArguments s.layout t := by
  refine ⟨stateArg, ?_, ?_, ?_⟩
  · intro a fits
    exact updates.readable _ (frameSavedCanRead _ _ (loaded.read _ _ (Or.inl rfl) (Or.inl fits)))
  · intro a fits
    rw [updates.writable, frameSavedCanWrite]
    exact loaded.write _ _ (Or.inl rfl) (Or.inl fits)
  · rw [index]
    have fp : s.machine.sp - 112 = (localStack os.profile s.machine.sp).base := by
      simp [localStack, stackRegion, frameBytes]
    rw [fp]
    exact updates.readable _ (frameSavedCanRead _ _ (frameReadable loaded (off := 96) (by decide)))

end Quic.RecvPN.ARM64
