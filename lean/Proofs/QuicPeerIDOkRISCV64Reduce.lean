import Proofs.QuicPeerIDOkRISCV64Reading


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

def pairLog (base : Address) (s : RAMMachine) (k : Nat) :=
  [touch base (equalOff+6) false (offset (idPtr s) k) 1,
    touch base (equalOff+10) false (offset (expected s) k) 1,
    quiet base (equalOff+14),quiet base (equalOff+18)]

structure Reduced (p : Placement) (base : Address) (s z t : RAMMachine) (k len : Nat) : Prop where
  read : Reading p base s z t (equalOff+20)
  left : HasWord t 10 (offset (idPtr s) k)
  right : HasWord t 11 (offset (expected s) k)
  remain : HasWord t 12 (BitVec.ofNat 64 (len-k))
  out : HasWord t 13 (slot s 44)
  acc : ∃ v, HasWord t 14 v ∧ (v = 0 ↔ same p s z (k+1))

theorem reducePair (e : Entry p base s perm) (h : Scanning p base s z t (equalOff+6) k len)
    (fit : k < 48) :
    ∃ u, Path base t (pairLog base s k) u ∧ Reduced p base s z u k len := by
  have left : readAt s (offset (idPtr s) k) 1 := by
    rw [idPtr,cursor,plus]
    exact .inr (.inl ⟨rfl,270+k,by omega,rfl⟩)
  have right : readAt s (offset (expected s) k) 1 := by
    rw [show offset (expected s) k = offset (tls s) (656+k) from plus _ 656 k]
    exact .inr (.inr ⟨.inl rfl,656+k,by omega,rfl,by omega⟩)
  obtain ⟨p0,a⟩ := h.read.fixed.pos.load1 e h.left (.inr (valid 10 (by decide))) 15 (valid 15 (by decide))
    0 equal6 (by rw [show sign_extend (m:=64) (0 : BitVec 12) = 0 from rfl];simp) left (by omega)
  have f := h.read.other a (by decide) (by decide)
  have obs : observe (offset base (equalOff+6)) (equalOff+6) t =
      touch base (equalOff+6) false (offset (idPtr s) k) 1 := by rw [← reg10 h.left];rfl
  rw [obs] at p0
  have rightReg := carried a h.right (by decide)
  obtain ⟨p1,b⟩ := a.load1 e rightReg (.inr (valid 11 (by decide))) 16 (valid 16 (by decide))
    0 equal10 (by rw [show sign_extend (m:=64) (0 : BitVec 12) = 0 from rfl];simp) right (by omega)
  have obs' : ∀ m, HasWord m 11 (offset (expected s) k) →
      observe (offset base (equalOff+10)) (equalOff+10) m =
      touch base (equalOff+10) false (offset (expected s) k) 1 := by
    intro m r;rw [← reg11 r];rfl
  change Path base _ [observe (offset base (equalOff+10)) (equalOff+10) _] _ at p1
  rw [obs' _ rightReg] at p1
  have g := f.other b (by decide) (by decide)
  obtain ⟨p2,c⟩ := b.diff e (carried b (written a (by decide)) (by decide)) (written b (by decide))
  have j := g.other c (by decide) (by decide)
  obtain ⟨acc,v,inv⟩ := h.acc
  obtain ⟨p3,d⟩ := c.orReg e (carried c (carried b (carried a v (by decide)) (by decide)) (by decide))
    (written c (by decide)) (.inr (valid 14 (by decide))) (.inr (valid 15 (by decide))) 14 (valid 14 (by decide)) equal18
  refine ⟨_,p0.trans (p1.trans (p2.trans p3)),j.other d (by decide) (by decide),
    carried d (carried c (carried b (carried a h.left (by decide)) (by decide)) (by decide)) (by decide),
    carried d (carried c (carried b (carried a h.right (by decide)) (by decide)) (by decide)) (by decide),
    carried d (carried c (carried b (carried a h.remain (by decide)) (by decide)) (by decide)) (by decide),
    carried d (carried c (carried b (carried a h.out (by decide)) (by decide)) (by decide)) (by decide),
    _,written d (by decide),?_⟩
  change (acc ||| (((view p t).byteAt (offset (idPtr s) k)).zeroExtend 64 ^^^
    ((view p t).byteAt (offset (expected s) k)).zeroExtend 64)) = 0 ↔ _
  rw [nonzeroStep,inv,h.read.mem,sameSucc]

def advanceLog (base : Address) :=
  [quiet base (equalOff+20),quiet base (equalOff+22),quiet base (equalOff+24),quiet base (equalOff+26)]

theorem advance (e : Entry p base s perm) (h : Reduced p base s z t k len) (fit : k < len) :
    ∃ u, Path base t (advanceLog base) u ∧ Scanning p base s z u (equalOff+4) (k+1) len := by
  obtain ⟨p0,a⟩ := h.read.fixed.pos.addi e h.left (.inr (valid 10 (by decide))) 10 (valid 10 (by decide)) 1 equal20
  have left : offset (idPtr s) k + sign_extend (m:=64) (1 : BitVec 12) = offset (idPtr s) (k+1) :=
    addOffset _ _ 1
  rw [left] at p0 a
  have f := h.read.other a (by decide) (by decide)
  obtain ⟨p1,b⟩ := a.addi e (carried a h.right (by decide)) (.inr (valid 11 (by decide))) 11 (valid 11 (by decide)) 1 equal22
  have right : offset (expected s) k + sign_extend (m:=64) (1 : BitVec 12) = offset (expected s) (k+1) :=
    addOffset _ _ 1
  rw [right] at p1 b
  have g := f.other b (by decide) (by decide)
  obtain ⟨p2,c⟩ := b.addi e (carried b (carried a h.remain (by decide)) (by decide))
    (.inr (valid 12 (by decide))) 12 (valid 12 (by decide)) (-1) equal24
  have less : BitVec.ofNat 64 (len-k) + sign_extend (m:=64) (-1 : BitVec 12) =
      BitVec.ofNat 64 (len-(k+1)) := by
    rw [show sign_extend (m:=64) (-1 : BitVec 12) = -(BitVec.ofNat 64 1) by decide]
    exact decCount (i:=1) fit
  rw [less] at p2 c
  have j := g.other c (by decide) (by decide)
  obtain ⟨p3,d⟩ := c.go (dest:=equalOff+4) e (-22) equal26 (by rw [offset,BitVec.add_assoc];rfl) (by decide)
  obtain ⟨acc,v,inv⟩ := h.acc
  exact ⟨_,p0.trans (p1.trans (p2.trans p3)),j.jump d,
    (carried c (carried b (written a (by decide)) (by decide)) (by decide)).jump,
    (carried c (written b (by decide)) (by decide)).jump,(written c (by decide)).jump,
    (carried c (carried b (carried a h.out (by decide)) (by decide)) (by decide)).jump,
    acc,(carried c (carried b (carried a v (by decide)) (by decide)) (by decide)).jump,inv⟩

end Quic.PeerIDOk.RISCV64
