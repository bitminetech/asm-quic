import Proofs.QuicExpandLabelRISCV64Live


noncomputable section
namespace Quic.ExpandLabel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.ExpandLabel.Registered
open Quic.HkdfExtract (within atByte Stack Delta inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {tag next v x y src : Address}

def Origin (root : Nat) := root = copyOff ∨ root = 100 ∨ root = 258 ∨ root = 346 ∨ root = 474

theorem Moving.temp (h : Moving tag p base src s z t root pc off m len k)
    (pos : At p base s (set t next j v) pc2) (r : j = 13 ∨ j = 14 ∨ j = 15) :
    Moving tag p base src s z (set t next j v) root pc2 off m len k := by
  rcases r with rfl|rfl|rfl <;>
    exact ⟨h.live.other pos (by decide) (by decide),h.dest.keep (by decide),h.src.keep (by decide),
      h.num.keep (by decide),fun eq => (h.ret eq).keep (by decide)⟩

theorem Moving.jump (h : Moving tag p base src s z t root pc off m len k)
    (pos : At p base s (jumped t x y) pc2) :
    Moving tag p base src s z (jumped t x y) root pc2 off m len k :=
  ⟨h.live.jump pos,h.dest.jump,h.src.jump,h.num.jump,fun eq => (h.ret eq).jump⟩

theorem Moving.skip (h : Moving tag p base src s z t root pc off m len k)
    (pos : At p base s (skipped t x) pc2) :
    Moving tag p base src s z (skipped t x) root pc2 off m len k :=
  ⟨h.live.skip pos,h.dest.skip,h.src.skip,h.num.skip,fun eq => (h.ret eq).skip⟩

def testLog (base : Address) (root : Nat) :=
  [quiet base (root+2),quiet base (root+6),quiet base (root+8)]

theorem testAlign (e : Entry p base s perm) (o : Origin root)
    (h : Moving tag p base src s z t root (root+2) off m len 0) :
    ∃ u, Path base t (testLog base root) u ∧ Moving tag p base src s z u root
      (if mask (stack s) src off ≠ 0 then root+28 else root+10) off m len 0 := by
  have source := h.src
  rw [show offset src 0 = src by simp [offset]] at source
  have op : Certified (root+2) 4 (.RTYPE (r 11,r 10,r 13,.OR)) := by
    rcases o with rfl|rfl|rfl|rfl|rfl
    · exact child2
    · exact site102
    · exact site260
    · exact site348
    · exact site476
  obtain ⟨p1,a⟩ := h.live.pos.orReg e h.dest source (.inr (valid 10 (by decide))) (.inr (valid 11 (by decide)))
    13 (valid 13 (by decide)) op
  have f := h.temp a (by decide)
  have op2 : Certified (root+6) 2 (.ITYPE (7,r 13,r 13,.ANDI)) := by
    rcases o with rfl|rfl|rfl|rfl|rfl
    · exact child6
    · exact site106
    · exact site264
    · exact site352
    · exact site480
  obtain ⟨p2,b⟩ := a.andi e (written a (by decide)) (valid 13 (by decide)) 7 op2
  have g := f.temp b (by decide)
  have val : HasWord _ 13 (mask (stack s) src off) := written b (by decide)
  have op3 : Certified (root+8) 2 (.BTYPE (20,r 0,r 13,.BNE)) := by
    rcases o with rfl|rfl|rfl|rfl|rfl
    · exact child8
    · exact site108
    · exact site266
    · exact site354
    · exact site482
  obtain ⟨p3,c⟩ := b.branch (dest:=root+28) e val (.inr (valid 13 (by decide))) (zero _) (.inl rfl)
    .ne 20 op3 (by rcases o with rfl|rfl|rfl|rfl|rfl <;> rw [offset,BitVec.add_assoc] <;> rfl)
    (by rcases o with rfl|rfl|rfl|rfl|rfl <;> decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at p3 c
  have obs : ∀ u v, observe (offset base (root+2)) (root+2) t = quiet base (root+2) ∧
      observe (offset base (root+6)) (root+6) u = quiet base (root+6) ∧
      observe (offset base (root+8)) (root+8) v = quiet base (root+8) := by
    intro u v
    rcases o with rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩
  have q1 := (obs t t).1
  have q2 := fun u => (obs u t).2.1
  have q3 := fun u => (obs t u).2.2
  rw [q1] at p1
  change Path base _ [observe (offset base (root+6)) (root+6) _] _ at p2
  change Path base _ [observe (offset base (root+8)) (root+8) _] _ at p3
  rw [q2] at p2
  rw [q3] at p3
  by_cases fast : mask (stack s) src off = 0
  · simp only [fast,ne_eq,not_true_eq_false,if_false] at p3 c ⊢
    exact ⟨_,p1.trans (p2.trans p3),g.skip c⟩
  · simp only [if_pos fast] at p3 c ⊢
    exact ⟨_,p1.trans (p2.trans p3),g.jump c⟩

theorem beginWords (e : Entry p base s perm) (h : Moving tag p base src s z t copyOff (copyOff+10) off m len 0) :
    ∃ u, Path base t [quiet base (copyOff+10)] u ∧
      Moving tag p base src s z u copyOff (copyOff+12) off m len 0 ∧ HasWord u 14 8 := by
  obtain ⟨q,a⟩ := h.live.pos.addi e (zero _) (.inl rfl) 14 (valid 14 (by decide)) 8 child10
  rw [show (0 : Address) + sign_extend (m:=64) (8 : BitVec 12) = 8 by decide] at q a
  exact ⟨_,q,h.temp a (by decide),written a (by decide)⟩

end Quic.ExpandLabel.RISCV64
