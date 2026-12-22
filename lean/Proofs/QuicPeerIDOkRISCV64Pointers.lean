import Proofs.QuicPeerIDOkRISCV64Compare
import Proofs.QuicPeerIDOkRISCV64Restore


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

def extent (p : Placement) (s : RAMMachine) := idSize (size p s)

theorem extentBound (p : Placement) (s : RAMMachine) : extent p s ≤ 44 := by
  unfold extent idSize
  split <;> omega

def agrees (p : Placement) (s t : RAMMachine) :=
  collect (view p t).byteAt (idPtr s) (extent p s) =
    peerID (collect (view p s).byteAt (host s) (size p s))

theorem agrees.save (h : agrees p s t) (e : Entry p base s perm)
    (_pos : At p base s (store p t next (slot s i) 8 v) pc)
    (lo : 42 ≤ i) (hi : i < 46) : agrees p s (store p t next (slot s i) 8 v) := by
  refine Eq.trans ?_ h
  apply collect_same
  intro j hj
  have := extentBound p s
  apply outside e (slotGrant s hi)
  intro l hl
  rw [idPtr,cursor,slot,plus,plus]
  exact offset_ne (by omega) (by omega) (by omega)

theorem agrees.correct (h : agrees p s t) (e : Entry p base s perm) (f : Frame s t (writes p s)) :
    (Quic.BytesIs.reference (view p t).byteAt (idPtr s) (expected s) (extent p s) (idExtent p s)).2 =
      computed p s := by
  refine checked_result _ _ _ _ _ _ h ?_
  apply collect_same
  intro i hi
  have := e.idBound
  rw [show offset (tls s+656) i = offset (tls s) (656 + i) from plus _ 656 i]
  exact view_agrees f _ (e.tlsSep _ (by omega))

structure Pointers (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  fixed : Fixed p base s t 256
  left : HasWord t 10 (idPtr s)
  n : HasWord t 11 (BitVec.ofNat 64 (extent p s))
  right : HasWord t 12 (expected s)
  m : HasWord t 13 (BitVec.ofNat 64 (idExtent p s))
  key : agrees p s t

def pointersLog (base : Address) (s : RAMMachine) :=
  [quiet base 242,quiet base 246,quiet base 248,touch base 252 false (offset (tls s) 648) 8]

theorem pointers (e : Entry p base s perm) (h : Ready p base s t) :
    ∃ u, Path base t (pointersLog base s) u ∧ Pointers p base s u := by
  obtain ⟨p0,a⟩ := h.fixed.pos.addi e h.fixed.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 270 site242
  have f := h.fixed.other a (by decide) (by decide)
  obtain ⟨p1,b⟩ := a.addReg e (zero _) (carried a h.count (by decide)) (.inl rfl) (.inr (valid 20 (by decide)))
    11 (valid 11 (by decide)) site246
  rw [show (0 : Address) + BitVec.ofNat 64 (idSize (size p s)) = BitVec.ofNat 64 (idSize (size p s)) by simp] at p1 b
  have g := f.other b (by decide) (by decide)
  obtain ⟨p2,c⟩ := b.addi e g.bp (.inr (valid 18 (by decide))) 12 (valid 12 (by decide)) 656 site248
  have j := g.other c (by decide) (by decide)
  obtain ⟨p3,d⟩ := c.load8 e j.bp (.inr (valid 18 (by decide))) 13 (valid 13 (by decide))
    648 site252 (d:=offset (tls s) 648) rfl (tlsGrant e _ (by decide) (by decide)) (tlsAligned e _ (by decide) (by decide))
  have obs : ∀ u, HasWord u 18 (tls s) → observe (offset base 252) 252 u =
      touch base 252 false (offset (tls s) 648) 8 := by intro u v;rw [← reg18 v];rfl
  change Path base _ [observe (offset base 252) 252 _] _ at p3
  rw [obs _ j.bp] at p3
  rw [tlsWord e j.pos.frame 648 (by decide)] at p3 d
  refine ⟨_,p0.trans (p1.trans (p2.trans p3)),j.other d (by decide) (by decide),
    carried d (carried c (carried b (written a (by decide)) (by decide)) (by decide)) (by decide),
    carried d (carried c (written b (by decide)) (by decide)) (by decide),carried d (written c (by decide)) (by decide),
    ?_,h.bytes⟩
  have val := written d (by decide)
  simpa [idExtent,offset] using val

structure Staged (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  fixed : Fixed p base s t 260
  left : HasWord t 10 (idPtr s)
  right : HasWord t 12 (expected s)
  nval : rd p t (slot s 42) = BitVec.ofNat 64 (extent p s)
  mval : rd p t (slot s 43) = BitVec.ofNat 64 (idExtent p s)
  key : agrees p s t

def stageLog (base : Address) (s : RAMMachine) :=
  [touch base 256 true (cursor s 336) 8,touch base 258 true (cursor s 344) 8]

theorem stageCounts (e : Entry p base s perm) (h : Pointers p base s t) :
    ∃ u, Path base t (stageLog base s) u ∧ Staged p base s u := by
  obtain ⟨p0,a⟩ := h.fixed.pos.store8 e h.fixed.sp h.n (.inr (valid 2 (by decide))) (.inr (valid 11 (by decide)))
    336 site256 (d:=slot s 42) rfl (slotGrant s (by decide)) (slotAligned e (by decide))
  have f := h.fixed.save e a (by decide) (by decide)
  obtain ⟨p1,b⟩ := a.store8 e f.sp h.m.stored (.inr (valid 2 (by decide))) (.inr (valid 13 (by decide)))
    344 site258 (d:=slot s 43) rfl (slotGrant s (by decide)) (slotAligned e (by decide))
  rw [seenStack (base:=base) h.fixed.sp 256 336 8 true (fun _ => rfl)] at p0
  change Path base _ [observe (offset base 258) 258 _] _ at p1
  rw [seenStack (base:=base) f.sp 258 344 8 true (fun _ => rfl)] at p1
  refine ⟨_,p0.trans p1,f.save e b (by decide) (by decide),h.left.stored.stored,h.right.stored.stored,?_,
    storedWord e (slotGrant s (by decide)) _,(h.key.save e a (by decide) (by decide)).save e b (by decide) (by decide)⟩
  unfold rd
  rw [slotOther e (by decide) (by decide) (by decide)]
  exact storedWord e (slotGrant s (by decide)) _

end Quic.PeerIDOk.RISCV64
