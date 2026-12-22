import Proofs.QuicPeerIDOkRISCV64Return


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

structure Args (p : Placement) (base : Address) (s z t : RAMMachine) (pc n m : Nat) : Prop where
  read : Reading p base s z t pc
  left : HasWord t 10 (idPtr s)
  count : HasWord t 11 (slot s 42)
  right : HasWord t 12 (expected s)
  extent : HasWord t 13 (slot s 43)
  out : HasWord t 14 (slot s 44)
  nval : rd p z (slot s 42) = BitVec.ofNat 64 n
  mval : rd p z (slot s 43) = BitVec.ofNat 64 m

theorem Args.other (h : Args p base s z t pc n m) (pos : At p base s (set t next j v) pc2)
    (tmp : j = 5 ∨ j = 6) : Args p base s z (set t next j v) pc2 n m := by
  rcases tmp with rfl|rfl <;>
    exact ⟨h.read.other pos (by decide) (by decide),h.left.keep (by decide),h.count.keep (by decide),
      h.right.keep (by decide),h.extent.keep (by decide),h.out.keep (by decide),h.nval,h.mval⟩

theorem Args.skip (h : Args p base s z t pc n m) (pos : At p base s (skipped t x) pc2) :
    Args p base s z (skipped t x) pc2 n m :=
  ⟨h.read.skip pos,h.left.skip,h.count.skip,h.right.skip,h.extent.skip,h.out.skip,h.nval,h.mval⟩

structure Pair (p : Placement) (base : Address) (s z t : RAMMachine) (n : Nat) : Prop where
  read : Reading p base s z t equalOff
  left : HasWord t 10 (idPtr s)
  right : HasWord t 11 (expected s)
  sizePtr : HasWord t 12 (slot s 42)
  out : HasWord t 13 (slot s 44)
  nval : rd p z (slot s 42) = BitVec.ofNat 64 n

def tailLog (base : Address) :=
  [quiet base (compareOff+12),quiet base (compareOff+16),quiet base (compareOff+20),
    quiet base (compareOff+24),quiet base (compareOff+28)]

theorem tailCall (e : Entry p base s perm) (h : Args p base s z t (compareOff+12) n m) :
    ∃ u, Path base t (tailLog base) u ∧ Pair p base s z u n := by
  have zeroImm (v : Address) : v + sign_extend (m:=64) (0 : BitVec 12) = v := by
    rw [show sign_extend (m:=64) (0 : BitVec 12) = 0 from rfl];simp
  obtain ⟨p0,a⟩ := h.read.fixed.pos.addi e h.count (.inr (valid 11 (by decide))) 5 (valid 5 (by decide)) 0 compare12
  rw [zeroImm] at p0 a
  have f := h.other a (by decide)
  obtain ⟨p1,b⟩ := a.addi e f.right (.inr (valid 12 (by decide))) 11 (valid 11 (by decide)) 0 compare16
  rw [zeroImm] at p1 b
  have g := f.read.other b (by decide) (by decide)
  obtain ⟨p2,c⟩ := b.addi e (carried b (written a (by decide)) (by decide)) (.inr (valid 5 (by decide)))
    12 (valid 12 (by decide)) 0 compare20
  rw [zeroImm] at p2 c
  have j := g.other c (by decide) (by decide)
  obtain ⟨p3,d⟩ := c.addi e (carried c (carried b f.out (by decide)) (by decide)) (.inr (valid 14 (by decide)))
    13 (valid 13 (by decide)) 0 compare24
  rw [zeroImm] at p3 d
  have l := j.other d (by decide) (by decide)
  obtain ⟨p4,r⟩ := d.go (dest:=equalOff) e (-7212) compare28 (by rw [offset,BitVec.add_assoc];rfl) (by decide)
  exact ⟨_,p0.trans (p1.trans (p2.trans (p3.trans p4))),l.jump r,
    (carried d (carried c (carried b f.left (by decide)) (by decide)) (by decide)).jump,
    (carried d (carried c (written b (by decide)) (by decide)) (by decide)).jump,
    (carried d (written c (by decide)) (by decide)).jump,(written d (by decide)).jump,h.nval⟩

def beginLog (base : Address) (s : RAMMachine) :=
  [touch base equalOff false (slot s 42) 8,quiet base (equalOff+2)]

theorem beginScan (e : Entry p base s perm) (h : Pair p base s z t n) :
    ∃ u, Path base t (beginLog base s) u ∧ Scanning p base s z u (equalOff+4) 0 n := by
  obtain ⟨p0,a⟩ := h.read.fixed.pos.load8 e h.sizePtr (.inr (valid 12 (by decide))) 12 (valid 12 (by decide))
    0 equal0 (d:=slot s 42) (by rw [show sign_extend (m:=64) (0 : BitVec 12) = 0 from rfl];simp)
    (.inl ⟨rfl,42,by decide,rfl⟩) (slotAligned e (by decide))
  have obs : observe (offset base equalOff) equalOff t = touch base equalOff false (slot s 42) 8 := by
    rw [← reg12 h.sizePtr];rfl
  have nval := h.nval
  unfold rd at nval
  rw [obs,h.read.mem,nval] at p0
  rw [h.read.mem,nval] at a
  have f := h.read.other a (by decide) (by decide)
  obtain ⟨p1,b⟩ := a.addi e (zero _) (.inl rfl) 14 (valid 14 (by decide)) 0 equal2
  refine ⟨_,p0.trans p1,f.other b (by decide) (by decide),?_,?_,
    carried b (written a (by decide)) (by decide),carried b (carried a h.out (by decide)) (by decide),
    0,written b (by decide),?_⟩
  · rw [show offset (idPtr s) 0 = idPtr s by simp [offset]]
    exact carried b (carried a h.left (by decide)) (by decide)
  · rw [show offset (expected s) 0 = expected s by simp [offset]]
    exact carried b (carried a h.right (by decide)) (by decide)
  · exact ⟨fun _ i hi => (Nat.not_lt_zero i hi).elim,fun _ => rfl⟩

end Quic.PeerIDOk.RISCV64
