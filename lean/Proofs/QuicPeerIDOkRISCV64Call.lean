import Proofs.QuicPeerIDOkRISCV64Extra


noncomputable section
namespace Quic.PeerIDOk.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y : Address}

def tag : Address := 0x2012000000000000

structure Tagged (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  fixed : Fixed p base s t 230
  hdr : Header p s t 136
  bytes : collect (view p t).byteAt (cursor s 136) (size p s) =
    collect (view p s).byteAt (host s) (size p s)
  word : rd p t (slot s 33) = tag

def tagLog (base : Address) (s : RAMMachine) :=
  [quiet base 222,quiet base 224,quiet base 226,touch base 228 true (cursor s 264) 8]

theorem tagged (e : Entry p base s perm) (h : Copied p base s t 222 136) :
    ∃ u, Path base t (tagLog base s) u ∧ Tagged p base s u := by
  obtain ⟨p0,a⟩ := h.fixed.pos.upper e
  have f := h.fixed.temp a (by decide) (by decide) (by decide)
  obtain ⟨p1,b⟩ := a.addi e (written a (by decide)) (.inr (valid 5 (by decide))) 5 (valid 5 (by decide)) 18 site224
  have g := f.temp b (by decide) (by decide) (by decide)
  obtain ⟨p2,c⟩ := b.shift e (written b (by decide))
  have j := g.temp c (by decide) (by decide) (by decide)
  obtain ⟨p3,d⟩ := c.store8 e j.sp (written c (by decide)) (.inr (valid 2 (by decide))) (.inr (valid 5 (by decide)))
    264 site228 (d:=slot s 33) rfl (slotGrant s (by decide)) (slotAligned e (by decide))
  rw [seenStack (base:=base) j.sp 228 264 8 true (fun _ => rfl)] at p3
  refine ⟨_,p0.trans (p1.trans (p2.trans p3)),j.save e d (by decide) (by decide),?_,?_,
    storedWord e (slotGrant _ (by decide)) tag⟩
  · have hdr := h.hdr
    rw [Header,if_neg (by decide)] at hdr ⊢
    unfold rd
    rw [slotOther e (by decide) (by decide) (by decide),slotOther e (by decide) (by decide) (by decide),
        slotOther e (by decide) (by decide) (by decide)]
    exact hdr
  · refine Eq.trans ?_ h.bytes
    apply collect_same
    intro i hi
    have := e.hostBound
    apply outside e (slotGrant _ (by decide))
    intro l hl
    rw [cursor,slot,plus,plus]
    exact offset_ne (by omega) (by omega) (by omega)

structure Entered (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (shaPC base)
  ret : t.regs.get? .x1 = some (offset base 238)
  arg : t.regs.get? .x10 = some (buf s)
  dest : t.regs.get? .x11 = some (digestPtr s)
  sp : t.regs.get? .x2 = some (stack s)
  init : Native.Initialized t
  frame : Frame s t (writes p s)
  slots : Slots p s t
  hdr : rd p t (slot s 14) = 152 ∧ rd p t (slot s 15) = 24 ∧ rd p t (slot s 16) = BitVec.ofNat 64 (size p s)
  bytes : collect (view p t).byteAt (cursor s 136) (size p s) =
    collect (view p s).byteAt (host s) (size p s)
  word : rd p t (slot s 33) = tag
  bp : HasWord t 18 (tls s)
  len : HasWord t 19 (BitVec.ofNat 64 (size p s))
  bound : size p s ≤ 128

def enterLog (base : Address) := [quiet base 230,quiet base 232,quiet base 234]

theorem enter (e : Entry p base s perm) (g : Tagged p base s t) :
    ∃ u, Path base t (enterLog base) u ∧ Entered p base s u := by
  have h := g.fixed
  have hdr := g.hdr
  rw [Header,if_neg (by decide)] at hdr
  obtain ⟨move,pos⟩ := h.pos.addi e h.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 112 site230
  obtain ⟨move',pos'⟩ := pos.addi e (carried pos h.sp (by decide)) (.inr (valid 2 (by decide)))
    11 (valid 11 (by decide)) 272 site232
  have call := pos'.call e
  refine ⟨_,move.trans (move'.trans call),read_put _ _ _,?_,?_,?_,?_,?_,?_,h.slots,hdr,g.bytes,g.word,?_,?_,e.hostBound⟩
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · simp only [called,stage,read_put_other _ .PC .x10 _ (by decide),
      read_put_other _ .x1 .x10 _ (by decide),read_put_other _ .nextPC .x10 _ (by decide)]
    exact carried pos' (written pos (by decide)) (by decide)
  · simp only [called,stage,read_put_other _ .PC .x11 _ (by decide),
      read_put_other _ .x1 .x11 _ (by decide),read_put_other _ .nextPC .x11 _ (by decide)]
    exact written pos' (by decide)
  · simp only [called,stage,read_put_other _ .PC .x2 _ (by decide),
      read_put_other _ .x1 .x2 _ (by decide),read_put_other _ .nextPC .x2 _ (by decide)]
    exact carried pos' (carried pos h.sp (by decide)) (by decide)
  · repeat apply Native.initialized_put
    exact h.init
  · unfold called set stage
    repeat (refine frame_put ?_ _ _ ?_; all_goals try rfl)
    exact h.pos.frame
  · change (called _ _).regs.get? .x18 = some _
    simp only [called,stage,read_put_other _ .PC .x18 _ (by decide),
      read_put_other _ .x1 .x18 _ (by decide),read_put_other _ .nextPC .x18 _ (by decide)]
    exact carried pos' (carried pos h.bp (by decide)) (by decide)
  · change (called _ _).regs.get? .x19 = some _
    simp only [called,stage,read_put_other _ .PC .x19 _ (by decide),
      read_put_other _ .x1 .x19 _ (by decide),read_put_other _ .nextPC .x19 _ (by decide)]
    exact carried pos' (carried pos h.len (by decide)) (by decide)

#print axioms enter
end Quic.PeerIDOk.RISCV64
