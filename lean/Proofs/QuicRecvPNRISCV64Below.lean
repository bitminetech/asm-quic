import Proofs.QuicRecvPNRISCV64Above

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 150000

structure BelowHead (l : Load .linuxRV) (g : Guest) (off i : Nat) (before s : RAMMachine) : Prop where
  publish : PublishHead l g off s
  space : x19.has s g.layout.space.base
  packet : x20.has s (machinePacket g)
  cell : x5.has s (slot g i)
  count : x22.has s (machineCount g)
  next : x29.has s (BitVec.ofNat 64 (i + 1))
  bytes : ∀ a < 2^64, bytesAt g s a =
    wordStore (bytesAt g before) (slotAddress g.layout.space.base.toNat i) (machinePacket g).toNat a
  lowerNext : i + 1 < 12 → liveWord g s (slot g (i + 1)) = lowerWord g (i + 1)
  upperNext : i + 1 < 12 → liveWord g s (addr (slot g (i + 1)) 8) = upperWord g (i + 1)

theorem slotFollowingApart {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (i h : Nat) (next : i + 1 < 12) (half : h = 0 ∨ h = 8) :
    ∀ a < 8, ∀ b < 8, addr (addr (slot g (i + 1)) h) a ≠ addr (slot g i) b := by
  intro a aBound b bBound
  have curr := slotsZero loaded i (by omega)
  have later := slotsAddress loaded (i + 1) h next (by omega)
  have cw := slotNoWrap loaded i 0 (by omega) (Or.inl rfl)
  simp only [addr, BitVec.add_zero] at cw
  have lw := slotNoWrap loaded (i + 1) h next half
  intro eq
  have bad := congrArg BitVec.toNat eq
  rw [addrNat (addr (slot g (i + 1)) h) a (by omega), addrNat (slot g i) b (by omega), curr, later] at bad
  unfold slotAddress at bad
  omega

def belowStartEvents (l : Load .linuxRV) (g : Guest) (i : Nat) : List Access :=
  [event (addr l.actualEntry 86) 4 none (some (slot g i,8)),
    event (addr l.actualEntry 90) 4,event (addr l.actualEntry 94) 4]

theorem belowStart {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} {s : RAMMachine} (head : CellHead l g 86 i s)
    (active : i < (machineCount g).toNat) (legal : (machineCount g).toNat ≤ 12) :
    ∃ t, Fragment l g s (belowStartEvents l g i) [] t ∧
      BelowHead l g (if i + 1 < (machineCount g).toNat then 98 else 166) i s t := by
  let a := afterStore g s (addr l.actualEntry 86) 4 (slot g i) (machinePacket g)
  let n := BitVec.ofNat 64 (i + 1)
  let b := afterRegister x29 a (addr l.actualEntry 90) 4 n
  let t := afterBranch b (addr l.actualEntry 94) (addr l.actualEntry 166) 4 ((machineCount g).toNat ≤ i + 1)
  have pointer : slot g i + sign_extend (m := 64) (0 : BitVec 12) = slot g i := by
    change slot g i + 0#64 = _
    exact BitVec.add_zero _
  have grant : MayWrite g (slot g i) := by
    simpa only [addr, BitVec.add_zero] using slotWrite loaded i 0 (by omega) (Or.inl rfl)
  have write := storeAt (width := 4) loaded head.scan.prepared.site x5 x20 0 _ _ head.cell head.scan.prepared.pn
    (by decide) (by decide) (by decide) rfl (by rw [pointer]; exact grant)
  rw [pointer] at write
  have aSite : AtSite l g .receiver 90 a :=
    head.scan.prepared.site.afterStore (width := 4) loaded _ _ grant
  have aIndex : x23.has a (BitVec.ofNat 64 i) :=
    afterStoreKnown _ _ _ _ _ _ _ _ (by decide) (by decide) head.scan.index
  have increment : BitVec.ofNat 64 i + sign_extend (m := 64) (1 : BitVec 12) = n := by
    change BitVec.ofNat 64 i + BitVec.ofNat 64 1 = _
    exact (BitVec.ofNat_add _ _).symm
  have step := addiAt (width := 4) loaded aSite x23 x29 1 _ aIndex (by decide) (by decide) (by decide) rfl
  rw [increment] at step
  have bSite : AtSite l g .receiver 94 b := aSite.afterRegister (width := 4) x29 n (by simp [x29, Transient, ScratchRegister])
  have nextIndex : x29.has b n := afterRegisterKnown _ _ _ _ _ (by decide)
  have known (r : GPR) (v : Address) (npc : r.reg ≠ .PC) (nnext : r.reg ≠ .nextPC)
      (diff : r.reg ≠ x29.reg) (h : r.has s v) : r.has b v :=
    afterRegisterOther _ _ _ _ _ _ _ npc nnext diff
      (afterStoreKnown _ _ _ _ _ _ _ _ npc nnext h)
  have bCount : x22.has b (machineCount g) := known _ _ (by decide) (by decide) (by decide) head.scan.prepared.count
  have compare := branchAt (width := 4) loaded bSite .ge x29.number x22.number 72 n (machineCount g)
    (x29.stageRead nextIndex (by decide)) (x22.stageRead bCount (by decide))
    (addr l.actualEntry 166) (immediateBranch l.actualEntry 94 166 72 (by decide))
    (siteAligned loaded .receiver 166 (by decide)) (by decide) rfl
  have numeral : n.toNat = i + 1 := by simp [n, Nat.mod_eq_of_lt (show i + 1 < 2^64 by omega)]
  simp only [Branch.compare, numeral] at compare
  have site : AtSite l g .receiver (if (machineCount g).toNat ≤ i + 1 then 166 else 98) t :=
    afterBranchSite (dst := 166) (width := 4) bSite
  have routed : (if (machineCount g).toNat ≤ i + 1 then 166 else 98) =
      (if i + 1 < (machineCount g).toNat then 98 else 166) := by
    by_cases h : i + 1 < (machineCount g).toNat
    · simp [h, show ¬ (machineCount g).toNat ≤ i + 1 by omega]
    · simp [h, show (machineCount g).toNat ≤ i + 1 by omega]
  rw [routed] at site
  have preserved (r : GPR) (v : Address) (npc : r.reg ≠ .PC) (nnext : r.reg ≠ .nextPC)
      (diff : r.reg ≠ x29.reg) (h : r.has s v) : r.has t v :=
    afterBranchKnown r npc nnext (known r v npc nnext diff h)
  refine ⟨t, (write.append step).append compare, ⟨⟨site,
    preserved _ _ (by decide) (by decide) (by decide) head.scan.prepared.sp,
    preserved _ _ (by decide) (by decide) (by decide) head.scan.prepared.seen, ?_⟩,
    preserved _ _ (by decide) (by decide) (by decide) head.scan.prepared.space,
    preserved _ _ (by decide) (by decide) (by decide) head.scan.prepared.pn,
    preserved _ _ (by decide) (by decide) (by decide) head.cell,
    preserved _ _ (by decide) (by decide) (by decide) head.scan.prepared.count,
    afterBranchKnown _ (by decide) (by decide) nextIndex, ?_, ?_, ?_⟩⟩
  · intro j bound v initial
    change liveWord g t (frameSlot g (8 * j)) = v
    rw [show liveWord g t (frameSlot g (8 * j)) = liveWord g b (frameSlot g (8 * j)) from afterBranchWord]
    have h := savedAfterSlot loaded head.scan.prepared.saved (addr l.actualEntry 86) 4 i 0 (by omega) (Or.inl rfl) (machinePacket g) j bound v initial
    change liveWord g (afterStore g s (addr l.actualEntry 86) 4 (addr (slot g i) 0) (machinePacket g)) (frameSlot g (8 * j)) = v at h
    rw [show addr (slot g i) 0 = slot g i by simp [addr]] at h
    exact h
  · intro q valid
    have before := afterStoreBytes loaded s (addr l.actualEntry 86) 4 grant
      (by simpa only [addr, BitVec.add_zero] using slotNoWrap loaded i 0 (by omega) (Or.inl rfl))
      (machinePacket g) q valid
    rw [slotsZero loaded i (by omega)] at before
    unfold bytesAt
    rw [show liveByte g t (BitVec.ofNat 64 q) = liveByte g b (BitVec.ofNat 64 q) from afterBranchByte]
    exact before
  · intro bound
    rw [show liveWord g t (slot g (i + 1)) = liveWord g b (slot g (i + 1)) from afterBranchWord]
    change liveWord g (patchWord (stage s (addr l.actualEntry 86) 4) (g.physicalAt (slot g i)) (machinePacket g))
      (slot g (i + 1)) = _
    have apart := slotFollowingApart loaded i 0 bound (Or.inl rfl)
    rw [show addr (slot g (i + 1)) 0 = slot g (i + 1) by simp [addr]] at apart
    rw [patchWordOff loaded _ grant _ apart]
    have unchanged := wordSlotUnchanged loaded head.scan.prepared.outside (i + 1) 0 bound (Or.inl rfl)
    simpa only [addr, BitVec.add_zero] using unchanged
  · intro bound
    rw [show liveWord g t (addr (slot g (i + 1)) 8) = liveWord g b (addr (slot g (i + 1)) 8) from afterBranchWord]
    change liveWord g (patchWord (stage s (addr l.actualEntry 86) 4) (g.physicalAt (slot g i)) (machinePacket g)) _ = _
    rw [patchWordOff loaded _ grant _ (slotFollowingApart loaded i 8 bound (Or.inr rfl))]
    exact wordSlotUnchanged loaded head.scan.prepared.outside (i + 1) 8 bound (Or.inr rfl)

end Quic.RecvPN.RISCV64
