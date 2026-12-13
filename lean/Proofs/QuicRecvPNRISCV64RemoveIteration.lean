import Proofs.QuicRecvPNRISCV64LeafSlot

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 450000

structure RemoveTurn (l : Load .linuxRV) (g : Guest) (off i : Nat) (s : RAMMachine) : Prop where
  loop : RemoveLoop l g off i s
  next : x14.has s (BitVec.ofNat 64 (i + 1))

def removeGuardEvents (l : Load .linuxRV) : List Access :=
  [event (addr (Linked.removeEntry l) 18) 4, event (addr (Linked.removeEntry l) 22) 4]

theorem removeGuard {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} {s : RAMMachine} (head : RemoveLoop l g 18 i s)
    (legal : (machineCount g).toNat ≤ 12) (active : i < (machineCount g).toNat) :
    ∃ t, Fragment l g s (removeGuardEvents l) [] t ∧
      RemoveTurn l g (if i + 1 < (machineCount g).toNat then 26 else 52) i t ∧ bytesAt g t = bytesAt g s := by
  let base := Linked.removeEntry l
  let n := BitVec.ofNat 64 (i + 1)
  let a := afterRegister x14 s (addr base 18) 4 n
  let t := afterBranch a (addr base 22) (addr base 52) 4 ((machineCount g).toNat ≤ i + 1)
  have step0 := addiAt (width := 4) loaded head.frame.site x11 x14 1 _ head.index (by decide) (by decide) (by decide) rfl
  have numeral : BitVec.ofNat 64 i + sign_extend (m := 64) (1 : BitVec 12) = n :=
    (BitVec.ofNat_add i 1).symm
  rw [numeral] at step0
  have ha : LeafFrame l g .remove 22 126 a := head.frame.regular (width := 4) x14 _
    (by simp [x14, ScratchRegister]) (by decide) (by decide) (by decide)
  have aNext : x14.has a n := afterRegisterKnown _ _ _ _ _ (by decide)
  have aKnown (r : GPR) (v : Address) (npc : r.reg ≠ .PC) (nn : r.reg ≠ .nextPC) (other : r.reg ≠ x14.reg)
      (h : r.has s v) : r.has a v := afterRegisterOther _ _ _ _ _ _ _ npc nn other h
  have aCount : x12.has a (machineCount g) := aKnown _ _ (by decide) (by decide) (by decide) head.count
  have step1 := branchAt (width := 4) loaded ha.site .ge x14.number x12.number 30 n (machineCount g)
    (x14.stageRead aNext (by decide)) (x12.stageRead aCount (by decide))
    (addr base 52) (immediateBranch base 22 52 30 (by decide)) (siteAligned loaded .remove 52 (by decide)) (by decide) rfl
  have nNat : n.toNat = i + 1 := by simp [n, Nat.mod_eq_of_lt (show i + 1 < 2^64 by omega)]
  simp only [Branch.compare, nNat] at step1
  have frame : LeafFrame l g .remove (if (machineCount g).toNat ≤ i + 1 then 52 else 26) 126 t :=
    ha.branch (width := 4) (dst := 52)
  have route : (if (machineCount g).toNat ≤ i + 1 then 52 else 26) =
      (if i + 1 < (machineCount g).toNat then 26 else 52) := by
    by_cases h : i + 1 < (machineCount g).toNat
    · simp [h, show ¬ (machineCount g).toNat ≤ i + 1 by omega]
    · simp [h, show (machineCount g).toNat ≤ i + 1 by omega]
  rw [route] at frame
  have tKnown (r : GPR) (v : Address) (npc : r.reg ≠ .PC) (nn : r.reg ≠ .nextPC) (other : r.reg ≠ x14.reg)
      (h : r.has s v) : r.has t v := afterBranchKnown _ npc nn (aKnown _ _ npc nn other h)
  exact ⟨t, step0.append step1, ⟨⟨frame,
    tKnown _ _ (by decide) (by decide) (by decide) head.space,
    tKnown _ _ (by decide) (by decide) (by decide) head.count,
    tKnown _ _ (by decide) (by decide) (by decide) head.index,
    tKnown _ _ (by decide) (by decide) (by decide) head.first⟩,
    afterBranchKnown _ (by decide) (by decide) aNext⟩,
    afterBranchBytes g a (addr base 22) (addr base 52) 4 ((machineCount g).toNat ≤ i + 1)⟩

def removeMoveEvents (l : Load .linuxRV) (g : Guest) (i : Nat) : List Access :=
  let base := Linked.removeEntry l
  [event (addr base 26) 4,event (addr base 30) 2] ++
    copyEvents (im := .remove) (off := 32) l (slot g (i + 1)) (slot g i) ++
    [event (addr base 48) 2,event (addr base 50) 2]

theorem removeMove {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} {s : RAMMachine} (head : RemoveTurn l g 26 i s) (bound : i + 1 < 12) :
    ∃ t, Fragment l g s (removeMoveEvents l g i) [] t ∧ RemoveLoop l g 18 (i + 1) t ∧
      ∀ q < 2^64, bytesAt g t q = copyWords g s (slot g (i + 1)) (slot g i) q := by
  let base := Linked.removeEntry l
  let n := BitVec.ofNat 64 (i + 1)
  let src := slot g (i + 1)
  let dst := slot g i
  obtain ⟨a, compute, ha, ptr, bytes, keep⟩ :=
    leafSlot loaded slotRemoveCopy head.loop.frame (i + 1) bound head.next head.loop.first
  have write0 : MayWrite g dst := by
    simpa only [dst, addr, BitVec.add_zero] using slotWrite loaded i 0 (by omega) (Or.inl rfl)
  have read0 : MayRead g src := by
    simpa only [src, addr, BitVec.add_zero] using slotRead loaded (i + 1) 0 bound (Or.inl rfl)
  have fit0 : Fits g.layout.space dst 8 := by
    simpa only [dst, addr, BitVec.add_zero] using widenSpaceFits loaded (slotFits loaded i 0 (by omega) (Or.inl rfl))
  have wrap0 : dst.toNat + 8 ≤ 2^64 := by
    simpa only [dst, addr, BitVec.add_zero] using slotNoWrap loaded i 0 (by omega) (Or.inl rfl)
  obtain ⟨b, copied, hb, out, keep'⟩ := copyAt loaded copyRemoveSite ha src ptr src dst
    (zeroImmediate src) rfl (by have h := slotPrevious (g := g) (i + 1) (by omega); simpa [src,dst] using h)
    (by have h := slotPreviousHigh (g := g) (i + 1) (by omega); simpa [src,dst] using h)
    read0 (slotRead loaded (i + 1) 8 bound (Or.inr rfl)) write0 (slotWrite loaded i 8 (by omega) (Or.inr rfl))
    fit0 (widenSpaceFits loaded (slotFits loaded i 8 (by omega) (Or.inr rfl)))
    wrap0 (slotNoWrap loaded i 8 (by omega) (Or.inr rfl))
  have keepAll (r : GPR) (v : Address) (npc : r.reg ≠ .PC) (nn : r.reg ≠ .nextPC)
      (h15 : r.reg ≠ x15.reg) (h16 : r.reg ≠ x16.reg) (h17 : r.reg ≠ x17.reg) (known : r.has s v) : r.has b v := by
    exact keep' r v npc nn h16 h17 (keep r v npc nn h15 known)
  let c := afterRegister x11 b (addr base 48) 2 n
  let t := afterJump c (addr base 50) (addr base 18) 2
  have bNext : x14.has b n := keepAll _ _ (by decide) (by decide) (by decide) (by decide) (by decide) head.next
  have move := moveAt (width := 2) loaded hb.site x14 x11 _ bNext (by decide) (by decide) (by decide) rfl
  have hc : LeafFrame l g .remove 50 126 c := hb.regular (width := 2) x11 _
    (by simp [x11, ScratchRegister]) (by decide) (by decide) (by decide)
  have jump := jumpAt (width := 2) loaded hc.site (-32) (addr base 18)
    (immediateJump base 50 18 (-32) (by decide)) (siteAligned loaded .remove 18 (by decide)) (by decide) rfl
  have cIndex : x11.has c n := afterRegisterKnown _ _ _ _ _ (by decide)
  have preserved (r : GPR) (v : Address) (npc : r.reg ≠ .PC) (nn : r.reg ≠ .nextPC)
      (h15 : r.reg ≠ x15.reg) (h16 : r.reg ≠ x16.reg) (h17 : r.reg ≠ x17.reg)
      (h11 : r.reg ≠ x11.reg) (known : r.has s v) : r.has t v :=
    afterJumpKnown _ npc nn (afterRegisterOther _ _ _ _ _ _ _ npc nn h11 (keepAll _ _ npc nn h15 h16 h17 known))
  refine ⟨t, (compute.append copied).append (move.append jump), ⟨hc.jump (dst := 18) (width := 2),
    preserved _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) head.loop.space,
    preserved _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) head.loop.count,
    afterJumpKnown _ (by decide) (by decide) cIndex,
    preserved _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) head.loop.first⟩, ?_⟩
  intro q valid
  have sameWord (x : Address) : liveWord g a x = liveWord g s x := by
    apply liveWordCongr
    intro k _
    have same := congrFun bytes (addr x k).toNat
    unfold bytesAt at same
    simp only [show ∀ x : Address, BitVec.ofNat 64 x.toNat = x from fun x => BitVec.eq_of_toNat_eq (by simp)] at same
    exact congrArg UInt8.toBitVec same
  have result := out q valid
  unfold copyWords at result ⊢
  rw [bytes, sameWord, sameWord] at result
  exact result

end Quic.RecvPN.RISCV64
