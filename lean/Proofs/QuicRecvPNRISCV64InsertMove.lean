import Proofs.QuicRecvPNRISCV64InsertLoop

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 450000

def insertMoveEvents (l : Load .linuxRV) (g : Guest) (k : Nat) : List Access :=
  let base := Linked.insertEntry l
  [event (addr base 36) 4,event (addr base 40) 2] ++
    copyEvents (im := .insert) (off := 42) l (slot g (k - 1)) (slot g k) ++
    [event (addr base 58) 2,event (addr base 60) 2]

theorem insertMove {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i k : Nat} {s : RAMMachine} (head : InsertLoop l g 36 i k s) (bound : k < 12) (ordered : i < k) :
    ∃ t, Fragment l g s (insertMoveEvents l g k) [] t ∧ InsertLoop l g 32 i (k - 1) t ∧
      ∀ q < 2^64, bytesAt g t q = copyWords g s (slot g (k - 1)) (slot g k) q := by
  let base := Linked.insertEntry l
  let n := BitVec.ofNat 64 (k - 1)
  let src := slot g (k - 1)
  let dst := slot g k
  obtain ⟨a, compute, ha, ptr, bytes, keep⟩ :=
    leafSlot loaded slotInsertCopy head.frame k bound head.cursor head.first
  have write0 : MayWrite g dst := by
    simpa only [dst, addr, BitVec.add_zero] using slotWrite loaded k 0 (by omega) (Or.inl rfl)
  have read0 : MayRead g src := by
    simpa only [src, addr, BitVec.add_zero] using slotRead loaded (k - 1) 0 (by omega) (Or.inl rfl)
  have fit0 : Fits g.layout.space dst 8 := by
    simpa only [dst, addr, BitVec.add_zero] using widenSpaceFits loaded (slotFits loaded k 0 (by omega) (Or.inl rfl))
  have wrap0 : dst.toNat + 8 ≤ 2^64 := by
    simpa only [dst, addr, BitVec.add_zero] using slotNoWrap loaded k 0 (by omega) (Or.inl rfl)
  obtain ⟨b, copied, hb, out, keep'⟩ := copyAt loaded copyInsertSite ha dst ptr src dst
    (slotPrevious (g := g) k (by omega)) (slotPreviousHigh (g := g) k (by omega)) (zeroImmediate dst) rfl
    read0 (slotRead loaded (k - 1) 8 (by omega) (Or.inr rfl)) write0 (slotWrite loaded k 8 bound (Or.inr rfl))
    fit0 (widenSpaceFits loaded (slotFits loaded k 8 bound (Or.inr rfl)))
    wrap0 (slotNoWrap loaded k 8 bound (Or.inr rfl))
  have keepAll (r : GPR) (v : Address) (npc : r.reg ≠ .PC) (nn : r.reg ≠ .nextPC)
      (h16 : r.reg ≠ x16.reg) (h17 : r.reg ≠ x17.reg) (h5 : r.reg ≠ x5.reg) (known : r.has s v) : r.has b v :=
    keep' r v npc nn h17 h5 (keep r v npc nn h16 known)
  let c := afterRegister x15 b (addr base 58) 2 n
  let t := afterJump c (addr base 60) (addr base 32) 2
  have bCursor : x15.has b (BitVec.ofNat 64 k) :=
    keepAll _ _ (by decide) (by decide) (by decide) (by decide) (by decide) head.cursor
  have move := addiAt (width := 2) loaded hb.site x15 x15 (-1) _ bCursor (by decide) (by decide) (by decide) rfl
  have cursorSub : BitVec.ofNat 64 k + sign_extend (m := 64) (-1 : BitVec 12) = n := by
    have splitK : k = (k - 1) + 1 := by omega
    have rew := congrArg (BitVec.ofNat 64) splitK
    rw [BitVec.ofNat_add] at rew
    change BitVec.ofNat 64 k + (-1 : BitVec 64) = _
    rw [rew, BitVec.add_assoc]
    exact BitVec.add_zero _
  rw [cursorSub] at move
  have hc : LeafFrame l g .insert 60 166 c := hb.regular (width := 2) x15 n
    (by simp [x15, ScratchRegister]) (by decide) (by decide) (by decide)
  have jump := jumpAt (width := 2) loaded hc.site (-28) (addr base 32)
    (immediateJump base 60 32 (-28) (by decide)) (siteAligned loaded .insert 32 (by decide)) (by decide) rfl
  have cCursor : x15.has c n := afterRegisterKnown _ _ _ _ _ (by decide)
  have preserved (r : GPR) (v : Address) (npc : r.reg ≠ .PC) (nn : r.reg ≠ .nextPC)
      (h16 : r.reg ≠ x16.reg) (h17 : r.reg ≠ x17.reg) (h5 : r.reg ≠ x5.reg)
      (h15 : r.reg ≠ x15.reg) (known : r.has s v) : r.has t v :=
    afterJumpKnown _ npc nn (afterRegisterOther _ _ _ _ _ _ _ npc nn h15 (keepAll _ _ npc nn h16 h17 h5 known))
  refine ⟨t, (compute.append copied).append (move.append jump), ⟨hc.jump (dst := 32) (width := 2),
    preserved _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) head.space,
    preserved _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) head.index,
    preserved _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) head.packet,
    preserved _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) head.count,
    preserved _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) head.first,
    afterJumpKnown _ (by decide) (by decide) cCursor⟩, ?_⟩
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
