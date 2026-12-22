import Proofs.QuicRandomRISCV64Chunk


noncomputable section
namespace Quic.Random.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Random.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len : Nat} {next v x y : Address}

variable {root : Nat}


def wordMoveLog (base : Address) (s : RAMMachine) (off k : Nat) :=
  [touch base (copyOff+16) false (offset (digestPtr s) k) 8,touch base (copyOff+18) true (cursor s (off+k)) 8,
   quiet base (copyOff+20),quiet base (copyOff+22),quiet base (copyOff+24),quiet base (copyOff+26)]

theorem wordMove (e : Entry p base s perm) (fast : mask s off = 0) (multiple : k % 8 = 0)
    (h : Moving p base s z t copyOff (copyOff+16) off m len k)
    (extent : off+len ≤ size s) (room : len ≤ 32) (fit : k+8 ≤ len) (eight : HasWord t 14 8) :
    ∃ u, Path base t (wordMoveLog base s off k) u ∧
      Moving p base s z u copyOff (copyOff+12) off m len (k+8) ∧ HasWord u 14 8 := by

  have obs0 : ∀ m, HasWord m 11 (offset (digestPtr s) k) →
      observe (offset base (copyOff+16)) (copyOff+16) m = touch base (copyOff+16) false (offset (digestPtr s) k) 8 := by
    intro m v
    rw [← reg11 v];rfl
  have obs1 : ∀ m, HasWord m 10 (cursor s (off+k)) →
      observe (offset base (copyOff+18)) (copyOff+18) m = touch base (copyOff+18) true (cursor s (off+k)) 8 := by
    intro m v
    rw [← reg10 v];rfl
  have obs2 : ∀ m,
      observe (offset base (copyOff+20)) (copyOff+20) m = quiet base (copyOff+20) := by
    intro m
    rfl
  have obs3 : ∀ m,
      observe (offset base (copyOff+22)) (copyOff+22) m = quiet base (copyOff+22) := by
    intro m
    rfl
  have obs4 : ∀ m,
      observe (offset base (copyOff+24)) (copyOff+24) m = quiet base (copyOff+24) := by
    intro m
    rfl
  have obs5 : ∀ m,
      observe (offset base (copyOff+26)) (copyOff+26) m = quiet base (copyOff+26) := by
    intro m
    rfl
  have grant : readAt s (offset (digestPtr s) k) 8 := by
    rw [sourceWord s (by omega) multiple]
    exact .inl ⟨rfl,22+k/8,by omega,rfl⟩
  have align : (offset (digestPtr s) k).toNat % 8 = 0 := by
    rw [sourceWord s (by omega) multiple];exact slotAligned e (by omega)
  have destAlign : (cursor s (off+k)).toNat % 8 = 0 := alignedDest e fast multiple (by omega)
  have ok := dstGrant (i:=off+k) (len:=8) s (by decide) (by omega) destAlign
  obtain ⟨p0,a⟩ := h.live.pos.load8 e h.src (.inr (valid 11 (by decide))) 15 (valid 15 (by decide))
    0 child16 (by rw [show sign_extend (m:=64) (0 : BitVec 12) = 0 from rfl];simp) grant align
  rw [obs0 _ h.src] at p0
  have f := h.temp a (by decide)
  obtain ⟨p1,b⟩ := a.store8 e f.dest (written a (by decide)) (.inr (valid 10 (by decide))) (.inr (valid 15 (by decide)))
    0 child18 (by rw [show sign_extend (m:=64) (0 : BitVec 12) = 0 from rfl];simp) ok destAlign
  change Path base _ [observe (offset base (copyOff+18)) (copyOff+18) _] _ at p1
  rw [obs1 _ f.dest] at p1
  have last := (storedLast b e (by omega) ok).trans f.last
  have g := f.live.emit b (wordKept e f.live.keep (by omega) (by omega) ok)
  obtain ⟨p2,c⟩ := b.addi e f.dest.stored (.inr (valid 10 (by decide))) 10 (valid 10 (by decide)) 8 child20
  have adv : cursor s (off+k) + sign_extend (m:=64) (8 : BitVec 12) = cursor s (off+(k+8)) :=
    incCursor _ _ _ 8
  rw [adv] at p2 c
  have h2 := g.other c (by decide) (by decide)
  obtain ⟨p3,d⟩ := c.addi e (carried c f.src.stored (by decide)) (.inr (valid 11 (by decide))) 11 (valid 11 (by decide)) 8 child22
  have adv' : offset (digestPtr s) k + sign_extend (m:=64) (8 : BitVec 12) = offset (digestPtr s) (k+8) :=
    addOffset _ _ 8
  rw [adv'] at p3 d
  have h3 := h2.other d (by decide) (by decide)
  obtain ⟨p4,l⟩ := d.addi e (carried d (carried c f.num.stored (by decide)) (by decide))
    (.inr (valid 12 (by decide))) 12 (valid 12 (by decide)) (-8) child24
  have less : BitVec.ofNat 64 (len-k) + sign_extend (m:=64) (-8 : BitVec 12) =
      BitVec.ofNat 64 (len-(k+8)) := by
    rw [show sign_extend (m:=64) (-8 : BitVec 12) = -(BitVec.ofNat 64 8) by decide]
    exact decCount (i:=8) fit
  rw [less] at p4 l
  have h4 := h3.other l (by decide) (by decide)
  obtain ⟨p5,j⟩ := l.go (dest:=(copyOff+12)) e (-14) child26
    (by rw [offset,BitVec.add_assoc] <;> rfl)
    (by decide)
  change Path base _ [observe (offset base (copyOff+20)) (copyOff+20) _] _ at p2
  rw [obs2] at p2
  change Path base _ [observe (offset base (copyOff+22)) (copyOff+22) _] _ at p3
  rw [obs3] at p3
  change Path base _ [observe (offset base (copyOff+24)) (copyOff+24) _] _ at p4
  rw [obs4] at p4
  change Path base _ [observe (offset base (copyOff+26)) (copyOff+26) _] _ at p5
  rw [obs5] at p5
  refine ⟨_,p0.trans (p1.trans (p2.trans (p3.trans (p4.trans p5)))),⟨h4.jump j,
    (carried l (carried d (written c (by decide)) (by decide)) (by decide)).jump,
    (carried l (written d (by decide)) (by decide)).jump,(written l (by decide)).jump,
    fun eq => (carried l (carried d (carried c (f.ret eq).stored (by decide)) (by decide)) (by decide)).jump,?_⟩,?_⟩
  · exact lastJump j (lastSet l (lastSet d (lastSet c last)))
  · exact (carried l (carried d (carried c (carried a eight (by decide)).stored (by decide)) (by decide)) (by decide)).jump

end Quic.Random.RISCV64
