import Proofs.QuicRandomRISCV64Gate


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

def Origin (root : Nat) := root = 138 ∨ root = copyOff

theorem Moving.temp (h : Moving p base s z t root pc off m len k)
    (pos : At p base s (set t next j v) pc2) (r : j = 13 ∨ j = 14 ∨ j = 15) :
    Moving p base s z (set t next j v) root pc2 off m len k := by
  rcases r with rfl|rfl|rfl <;>
    exact ⟨h.live.other pos (by decide) (by decide),h.dest.keep (by decide),h.src.keep (by decide),
      h.num.keep (by decide),fun eq => (h.ret eq).keep (by decide),h.last⟩

theorem Moving.jump (h : Moving p base s z t root pc off m len k)
    (pos : At p base s (jumped t x y) pc2) :
    Moving p base s z (jumped t x y) root pc2 off m len k :=
  ⟨h.live.jump pos,h.dest.jump,h.src.jump,h.num.jump,fun eq => (h.ret eq).jump,h.last⟩

theorem Moving.skip (h : Moving p base s z t root pc off m len k)
    (pos : At p base s (skipped t x) pc2) :
    Moving p base s z (skipped t x) root pc2 off m len k :=
  ⟨h.live.skip pos,h.dest.skip,h.src.skip,h.num.skip,fun eq => (h.ret eq).skip,h.last⟩

def testLog (base : Address) (root : Nat) :=
  [quiet base (root+2),quiet base (root+6),quiet base (root+8)]

theorem testAlign (e : Entry p base s perm) (o : Origin root)
    (h : Moving p base s z t root (root+2) off m len 0) :
    ∃ u, Path base t (testLog base root) u ∧ Moving p base s z u root
      (if mask s off ≠ 0 then root+28 else root+10) off m len 0 := by
  have src := h.src
  rw [show offset (digestPtr s) 0 = digestPtr s by simp [offset]] at src
  have op : Certified (root+2) 4 (.RTYPE (r 11,r 10,r 13,.OR)) := by
    rcases o with rfl|rfl;exact site140;exact child2
  obtain ⟨p1,a⟩ := h.live.pos.orReg e h.dest src (.inr (valid 10 (by decide))) (.inr (valid 11 (by decide)))
    13 (valid 13 (by decide)) op
  have f := h.temp a (by decide)
  have op2 : Certified (root+6) 2 (.ITYPE (7,r 13,r 13,.ANDI)) := by
    rcases o with rfl|rfl;exact site144;exact child6
  obtain ⟨p2,b⟩ := a.andi e (written a (by decide)) (valid 13 (by decide)) 7 op2
  have g := f.temp b (by decide)
  have val : HasWord _ 13 (mask s off) := written b (by decide)
  have op3 : Certified (root+8) 2 (.BTYPE (20,r 0,r 13,.BNE)) := by
    rcases o with rfl|rfl;exact site146;exact child8
  obtain ⟨p3,c⟩ := b.branch (dest:=root+28) e val (.inr (valid 13 (by decide))) (zero _) (.inl rfl)
    .ne 20 op3 (by rcases o with rfl|rfl <;> rw [offset,BitVec.add_assoc] <;> rfl)
    (by rcases o with rfl|rfl <;> decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at p3 c
  have obs : ∀ u v, observe (offset base (root+2)) (root+2) t = quiet base (root+2) ∧
      observe (offset base (root+6)) (root+6) u = quiet base (root+6) ∧
      observe (offset base (root+8)) (root+8) v = quiet base (root+8) := by
    intro u v
    rcases o with rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩
  have q1 := (obs t t).1
  have q2 := fun u => (obs u t).2.1
  have q3 := fun u => (obs t u).2.2
  rw [q1] at p1
  change Path base _ [observe (offset base (root+6)) (root+6) _] _ at p2
  change Path base _ [observe (offset base (root+8)) (root+8) _] _ at p3
  rw [q2] at p2
  rw [q3] at p3
  by_cases fast : mask s off = 0
  · simp only [fast,ne_eq,not_true_eq_false,if_false] at p3 c ⊢
    exact ⟨_,p1.trans (p2.trans p3),g.skip c⟩
  · simp only [if_pos fast] at p3 c ⊢
    exact ⟨_,p1.trans (p2.trans p3),g.jump c⟩

theorem beginWords (e : Entry p base s perm) (h : Moving p base s z t copyOff (copyOff+10) off m len 0) :
    ∃ u, Path base t [quiet base (copyOff+10)] u ∧
      Moving p base s z u copyOff (copyOff+12) off m len 0 ∧ HasWord u 14 8 := by
  obtain ⟨q,a⟩ := h.live.pos.addi e (zero _) (.inl rfl) 14 (valid 14 (by decide)) 8 child10
  rw [show (0 : Address) + sign_extend (m:=64) (8 : BitVec 12) = 8 by decide] at q a
  exact ⟨_,q,h.temp a (by decide),written a (by decide)⟩

end Quic.Random.RISCV64
