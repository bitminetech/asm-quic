import Proofs.QuicRecvPNARM64Memory

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 20000

def writeFrame (base : Address) (initial : Memory) (slots : List (Nat × Word)) : Memory :=
  slots.foldl (fun m (off, value) => m.write64 (addr base off) value) initial

theorem differentFrameWords (base : Address) {a b : Nat} (different : a ≠ b)
    (abound : a < 14) (bbound : b < 14) :
    ∀ i < 8, ∀ j < 8, addr (addr base (8*a)) i ≠ addr (addr base (8*b)) j := by
  intro i hi j hj eq
  rw [adjacentAdd, adjacentAdd] at eq
  have left : 8*a+i < 2^64 := by omega
  have right : 8*b+j < 2^64 := by omega
  have delta := congrArg (fun p : Address => (p - base).toNat) eq
  dsimp only at delta
  rw [relativeOffset base left, relativeOffset base right] at delta
  omega

theorem writeFrameReadOutside (base p : Address) (initial : Memory)
    (slots : List (Nat × Word))
    (apart : ∀ entry ∈ slots, ∀ i < 8, ∀ j < 8, addr p i ≠ addr (addr base entry.1) j) :
    (writeFrame base initial slots).read64 p = initial.read64 p := by
  induction slots generalizing initial with
  | nil => rfl
  | cons entry rest ih =>
    change (writeFrame base (initial.write64 (addr base entry.1) entry.2) rest).read64 p = _
    rw [ih _ (fun entry member => apart entry (List.mem_cons_of_mem _ member))]
    exact wordOutsideWrite64 _ _ _ _ (apart _ List.mem_cons_self)

theorem writeFrameCellOutside (base p : Address) (initial : Memory)
    (slots : List (Nat × Word))
    (apart : ∀ entry ∈ slots, ∀ i < 8, p ≠ addr (addr base entry.1) i) :
    (writeFrame base initial slots).cells p = initial.cells p := by
  induction slots generalizing initial with
  | nil => rfl
  | cons entry rest ih =>
    change (writeFrame base (initial.write64 (addr base entry.1) entry.2) rest).cells p = _
    rw [ih _ (fun entry member => apart entry (List.mem_cons_of_mem _ member))]
    exact write64StableCell _ _ _ _ (apart _ List.mem_cons_self)

theorem writeFrameCanRead (base p : Address) (initial : Memory)
    (slots : List (Nat × Word)) (allowed : initial.canRead p 8 = true) :
    (writeFrame base initial slots).canRead p 8 = true := by
  induction slots generalizing initial with
  | nil => exact allowed
  | cons entry rest ih =>
    exact ih _ (write64CanRead _ _ _ _ _ allowed)

theorem writeFrameKeepsImage (frame codeBase : Address) (initial : Memory)
    (slots : List (Nat × Word)) (code : Linked.Code)
    (image : HasImage codeBase code initial)
    (apart : ∀ entry ∈ slots, ∀ i < code.bytes.length, ∀ j < 8,
      addr codeBase i ≠ addr (addr frame entry.1) j) :
    HasImage codeBase code (writeFrame frame initial slots) := by
  induction slots generalizing initial with
  | nil => exact image
  | cons entry rest ih =>
    exact ih _ (write64KeepsImage image entry.2 (apart _ List.mem_cons_self))
      (fun entry member => apart entry (List.mem_cons_of_mem _ member))

private theorem savedSlots (s : State) {entry : Nat × Word} (member : entry ∈ frameSaveWords s) :
    ∃ i < 12, entry = (8 * i, s.readReg64 (frameRegister i)) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
  exact ⟨i, List.mem_range.mp hi, rfl⟩

theorem frameSavedCanRead (s : State) (p : Address) (allowed : s.mem.canRead p 8 = true) :
    (frameSavedMemory s).canRead p 8 = true :=
  writeFrameCanRead _ _ _ _ allowed

theorem frameSavedImage {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) (code : Linked.Code) (base : Address)
    (member : (⟨base, code.bytes.length⟩ : Region) ∈ codeRegions l)
    (image : HasImage base code s.machine.mem) :
    HasImage base code (frameSavedMemory s.machine) := by
  apply writeFrameKeepsImage _ _ _ _ _ image
  intro entry inside i hi j hj
  obtain ⟨k, hk, rfl⟩ := savedSlots s.machine inside
  change addr base i ≠ addr (addr (s.machine.sp - 112) (8*k)) j
  have fp : s.machine.sp - 112 = (localStack os.profile s.machine.sp).base := by
    simp [localStack, stackRegion, frameBytes]
  rw [fp, adjacentAdd]
  apply stackByteApart loaded.geom member _ hi j hj
  rw [frameBytes]
  omega

theorem frameSavedReadOutside (s : State) (p : Address)
    (apart : ∀ i < 8, ∀ j < 96, addr p i ≠ addr (s.sp - 112) j) :
    (frameSavedMemory s).read64 p = s.mem.read64 p := by
  apply writeFrameReadOutside
  intro entry inside i hi j hj
  obtain ⟨k, hk, rfl⟩ := savedSlots s inside
  rw [adjacentAdd]
  exact apart i hi (8*k+j) (by omega)

theorem frameSavedCellOutside (s : State) (p : Address)
    (apart : ∀ j < 96, p ≠ addr (s.sp - 112) j) :
    (frameSavedMemory s).cells p = s.mem.cells p := by
  apply writeFrameCellOutside
  intro entry inside i hi
  obtain ⟨k, hk, rfl⟩ := savedSlots s inside
  rw [adjacentAdd]
  exact apart (8*k+i) (by omega)

private theorem readWrittenSlot (base : Address) (m : Memory) (xs : List (Nat × Word))
    (uniq : (xs.map Prod.fst).Nodup)
    (indices : ∀ slot ∈ xs, ∃ i < 14, slot.1 = 8*i)
    {i : Nat} (small : i < 14) {v : Word} (member : (8*i, v) ∈ xs) :
    (writeFrame base m xs).read64 (addr base (8*i)) = v := by
  induction xs generalizing m with
  | nil => cases member
  | cons hd rest ih =>
    have unique := List.nodup_cons.mp uniq
    have tailIndices (slot : Nat × Word) (h : slot ∈ rest) :=
      indices slot (List.mem_cons_of_mem _ h)
    rcases List.mem_cons.mp member with head | tail
    · subst hd
      change (writeFrame base (m.write64 (addr base (8*i)) v) rest).read64 (addr base (8*i)) = _
      rw [writeFrameReadOutside]
      · exact wordOnWrite64 _ _ _
      · intro slot inRest
        obtain ⟨k, hk, he⟩ := tailIndices slot inRest
        rw [he]
        apply differentFrameWords _ _ small hk
        intro same
        apply unique.1
        exact List.mem_map.mpr ⟨slot, inRest, he.trans (congrArg (8 * ·) same).symm⟩
    · exact ih _ unique.2 tailIndices tail

theorem savedRegisterWord (s : State) (i : Nat) (hi : i < 12) :
    (frameSavedMemory s).read64 (addr (s.sp - 112) (8*i)) = s.readReg64 (frameRegister i) := by
  have distinct : ((frameSaveWords s).map Prod.fst).Nodup := by
    change [0,8,16,24,32,40,48,56,64,72,80,88].Nodup
    decide
  have indices (slot : Nat × Word) (h : slot ∈ frameSaveWords s) :
      ∃ k < 14, slot.1 = 8*k := by
    obtain ⟨k, hk, rfl⟩ := savedSlots s h
    exact ⟨k, by omega, rfl⟩
  have member : (8*i, s.readReg64 (frameRegister i)) ∈ frameSaveWords s :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  exact readWrittenSlot _ _ _ distinct indices (by omega) member

theorem frameApart {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    {r : Region} (disjoint : r.Disjoint (stackRegion os.profile s.machine.sp))
    (p : Address) (within : Fits r p 8) (valid : r.Valid) :
    ∀ i < 8, ∀ j < 112, addr p i ≠ addr (s.machine.sp - 112) j := by
  intro i hi j hj eq
  have wrap : (⟨p,8⟩ : Region).Valid := by
    unfold Region.Valid at valid
    unfold Fits at within
    change p.toNat + 8 ≤ 2^64
    omega
  have n := addrNat wrap hi
  change (addr p i).toNat = p.toNat + i at n
  have inside : r.Contains (addr p i) := by
    unfold Region.Contains Fits at *
    rw [n]
    omega
  have frame : (stackRegion os.profile s.machine.sp).Contains (addr (s.machine.sp - 112) j) := by
    have base : (stackRegion os.profile s.machine.sp).base = s.machine.sp - 112 := by
      simp [stackRegion, frameBytes]
    rw [← base]
    apply regionAt (loaded.geom.valid _ (by simp))
    change j < privateStackSize os.profile + os.profile.stack
    rw [frameBytes]
    omega
  exact disjoint _ inside (eq.symm ▸ frame)

theorem spaceApartFrame {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    (p : Address) (within : Fits s.layout.spaceRegion p 8) :
    ∀ i < 8, ∀ j < 112, addr p i ≠ addr (s.machine.sp - 112) j := by
  apply frameApart loaded (r := s.layout.space) _ p _ (loaded.geom.valid _ (by simp))
  · exact (List.pairwise_cons.mp loaded.geom.separate).1 _ (by simp)
  · unfold Fits at *
    have h := loaded.geom.extent.1
    change s.layout.space.base.toNat ≤ p.toNat ∧ p.toNat + 8 ≤ s.layout.space.base.toNat + spaceSize at within
    exact ⟨within.1, by omega⟩

theorem packetApartFrame {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s) :
    ∀ i < 8, ∀ j < 112, addr s.layout.packet.base i ≠ addr (s.machine.sp - 112) j := by
  apply frameApart loaded (r := s.layout.packet) _ _ _ (loaded.geom.valid _ (by simp))
  · have rest := (List.pairwise_cons.mp loaded.geom.separate).2
    exact (List.pairwise_cons.mp rest).1 _ (by simp)
  · change s.layout.packet.base.toNat ≤ s.layout.packet.base.toNat ∧
      s.layout.packet.base.toNat + 8 ≤ s.layout.packet.base.toNat + s.layout.packet.size
    have bound := loaded.geom.extent.2.1
    omega

end Quic.RecvPN.ARM64
