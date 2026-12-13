import Proofs.QuicRecvPNRISCV64Publish

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 1800000

structure InsertHead (l : Load .linuxRV) (g : Guest) (i : Nat) (s : RAMMachine) : Prop where
  prepared : BodyPrepared l g 152 s
  index : x29.has s (BitVec.ofNat 64 i)

def aboveAdjacent (g : Guest) (i : Nat) : Prop := machinePacket g = upperWord g i + 1

noncomputable instance (g : Guest) (i : Nat) : Decidable (aboveAdjacent g i) :=
  inferInstanceAs (Decidable (machinePacket g = upperWord g i + 1))

def aboveEvents (l : Load .linuxRV) (g : Guest) (i : Nat) : List Access :=
  [event (addr l.actualEntry 132) 4, event (addr l.actualEntry 136) 4] ++
    if aboveAdjacent g i then [event (addr l.actualEntry 140) 4 none (some (addr (slot g i) 8,8)),
      event (addr l.actualEntry 144) 2]
    else [event (addr l.actualEntry 146) 2,event (addr l.actualEntry 148) 2]

theorem atEnd {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} {s : RAMMachine} (head : ScanHead l g 150 i s) (idx : i = (machineCount g).toNat) :
    ∃ t, Fragment l g s [event (addr l.actualEntry 150) 2] [] t ∧ InsertHead l g i t := by
  have value : machineCount g = BitVec.ofNat 64 i := by rw [idx]; exact (BitVec.eq_of_toNat_eq (by simp))
  refine ⟨_,moveAt (width := 2) loaded head.prepared.site x22 x29 _ head.prepared.count
    (by decide) (by decide) (by decide) rfl, ?_⟩
  exact ⟨head.prepared.regular (width := 2) x29 (machineCount g) (by simp [x29, Transient, ScratchRegister])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    value ▸ afterRegisterKnown _ _ _ _ _ (by decide)⟩

theorem slotFits {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (i h : Nat) (idx : i < 12) (half : h = 0 ∨ h = 8) : Fits g.layout.spaceRegion (addr (slot g i) h) 8 := by
  rw [slot, addrPlus]
  exact (spaceWord loaded _ (by rcases half with rfl | rfl <;> omega)
    (by unfold spaceSize; rcases half with rfl | rfl <;> omega)).2

theorem slotNoWrap {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (i h : Nat) (idx : i < 12) (half : h = 0 ∨ h = 8) : (addr (slot g i) h).toNat + 8 ≤ 2^64 := by
  rw [slotsAddress loaded i h idx (by omega)]
  have size := spaceSizeBound loaded
  change g.layout.space.base.toNat + 496 ≤ 2^64 at size
  unfold slotAddress rangesOffset
  omega

theorem savedAfterSlot {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) {s : RAMMachine}
    (saved : ∀ j < 13, wordSaved g s j) (pc : Address) (width i h : Nat) (idx : i < 12) (half : h = 0 ∨ h = 8)
    (value : Address) :
    ∀ j < 13, wordSaved g (afterStore g s pc width (addr (slot g i) h) value) j := by
  intro j bound v known
  change liveWord g (patchWord (stage s pc width) (g.physicalAt (addr (slot g i) h)) value) (frameSlot g (8 * j)) = v
  rw [patchWordOff loaded _ (slotWrite loaded i h idx half) value
    (frameDataApart loaded (widenSpaceFits loaded (slotFits loaded i h idx half)) (by simp) _ (by omega))]
  exact saved j bound v known

theorem aboveCell {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} {s : RAMMachine} (head : CellHead l g 132 i s) (idx : i < 12) :
    ∃ t, Fragment l g s (aboveEvents l g i) [] t ∧
      if aboveAdjacent g i then
        PublishHead l g 166 t ∧ ∀ a < 2^64, bytesAt g t a =
          wordStore (bytesAt g s) (slotAddress g.layout.space.base.toNat i + 8) (machinePacket g).toNat a
      else InsertHead l g i t := by
  let value := upperWord g i + 1
  let a := afterRegister x28 s (addr l.actualEntry 132) 4 value
  have add := addiAt (width := 4) loaded head.scan.prepared.site x7 x28 1 _ head.hi
    (by decide) (by decide) (by decide) rfl
  have p : CellHead l g 136 i a := head.regular (width := 4) x28 value (by simp [x28, Transient, ScratchRegister])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have rhs : x28.has a value := afterRegisterKnown _ _ _ _ _ (by decide)
  have check := branchAt (width := 4) loaded p.scan.prepared.site .ne x20.number x28.number 10
    (machinePacket g) value (x20.stageRead p.scan.prepared.pn (by decide)) (x28.stageRead rhs (by decide))
    (addr l.actualEntry 146) (immediateBranch l.actualEntry 136 146 10 (by decide))
    (siteAligned loaded .receiver 146 (by decide)) (by decide) rfl
  let b := afterBranch a (addr l.actualEntry 136) (addr l.actualEntry 146) 4 (¬ aboveAdjacent g i)
  have bHead : CellHead l g (if ¬ aboveAdjacent g i then 146 else 140) i b := p.branch (dst := 146) (width := 4)
  by_cases adjacent : aboveAdjacent g i
  · have no : ¬ ¬ aboveAdjacent g i := fun fail => fail adjacent
    have h : CellHead l g 140 i b := by simpa only [if_neg no] using bHead
    let c := afterStore g b (addr l.actualEntry 140) 4 (addr (slot g i) 8) (machinePacket g)
    let t := afterJump c (addr l.actualEntry 144) (addr l.actualEntry 166) 2
    have permit := slotWrite loaded i 8 idx (Or.inr rfl)
    have write := storeAt (width := 4) loaded h.scan.prepared.site x5 x20 8 _ _ h.cell h.scan.prepared.pn
      (by decide) (by decide) (by decide) rfl permit
    have site : AtSite l g .receiver 144 c := h.scan.prepared.site.afterStore (width := 4) loaded _ _ permit
    have jump := jumpAt (width := 2) loaded site 22 (addr l.actualEntry 166)
      (immediateJump l.actualEntry 144 166 22 (by decide)) (siteAligned loaded .receiver 166 (by decide)) (by decide) rfl
    have sp : x2.has c (frameBase g) := afterStoreKnown _ _ _ _ _ _ _ _ (by decide) (by decide) h.scan.prepared.sp
    have seen : x24.has c g.layout.seen.base := afterStoreKnown _ _ _ _ _ _ _ _ (by decide) (by decide) h.scan.prepared.seen
    refine ⟨t, ?_, ?_⟩
    · simp only [aboveEvents, if_pos adjacent]
      exact (add.append check).append (write.append jump)
    · rw [if_pos adjacent]
      refine ⟨⟨afterJumpSite (dst := 166) (width := 2) site,
        afterJumpKnown _ (by decide) (by decide) sp, afterJumpKnown _ (by decide) (by decide) seen,
        savedAfterSlot loaded (s := b) h.scan.prepared.saved _ _ _ _ idx (Or.inr rfl) _⟩, ?_⟩
      intro q valid
      have result := afterStoreBytes loaded b (addr l.actualEntry 140) 4 permit
        (slotNoWrap loaded i 8 idx (Or.inr rfl)) (machinePacket g) q valid
      rw [slotsAddress loaded i 8 idx (by decide)] at result
      have unchanged : bytesAt g b = bytesAt g s := by
        funext k
        unfold bytesAt
        rw [show liveByte g b (BitVec.ofNat 64 k) = liveByte g a (BitVec.ofNat 64 k) from afterBranchByte]
        rfl
      rw [unchanged] at result
      exact result
  · have h : CellHead l g 146 i b := by simpa only [if_pos adjacent] using bHead
    let c := afterRegister x29 b (addr l.actualEntry 146) 2 (BitVec.ofNat 64 i)
    let t := afterJump c (addr l.actualEntry 148) (addr l.actualEntry 152) 2
    have move := moveAt (width := 2) loaded h.scan.prepared.site x23 x29 _ h.scan.index
      (by decide) (by decide) (by decide) rfl
    have p : BodyPrepared l g 148 c := h.scan.prepared.regular (width := 2) x29 _
      (by simp [x29, Transient, ScratchRegister]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have jump := jumpAt (width := 2) loaded p.site 4 (addr l.actualEntry 152)
      (immediateJump l.actualEntry 148 152 4 (by decide)) (siteAligned loaded .receiver 152 (by decide)) (by decide) rfl
    have iAt : x29.has c (BitVec.ofNat 64 i) := afterRegisterKnown _ _ _ _ _ (by decide)
    refine ⟨t, ?_, ?_⟩
    · simp only [aboveEvents, if_neg adjacent]
      exact (add.append check).append (move.append jump)
    · rw [if_neg adjacent]
      exact ⟨p.jump (dst := 152) (width := 2), afterJumpKnown _ (by decide) (by decide) iAt⟩

end Quic.RecvPN.RISCV64
