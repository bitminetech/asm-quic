import Proofs.QuicV3ARM64Lead

namespace Quic.V3.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (header reg)

set_option linter.unusedSimpArgs false
variable {vs : List Address} {i k j : Nat}

structure Partial (c : Call os) (s : State) (vs : List Address) (k i j : Nat) : Prop
    extends Loop c s vs (k+1) (i+(j+1)) where
  endAt : reg s 4 = num (i+width c i)
  payload : reg s 6 = acc c i j

theorem again (h : Copying c s vs k i j) (lt : j+1 < width c i) :
    ∃ t, Route c s [ev c.d.a 60,ev c.d.a 64] t ∧ Partial c t vs k i j ∧ t.pc = atByte c.d.a.entry 68 := by
  have test := innerTest h.toLive h.pc h.pos h.endAt
  have fits := h.fits
  have cap := c.d.cap
  have small : ¬ (num (i+width c i)).toNat ≤ (num (i+(j+1))).toNat := by
    simp only [num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i+width c i < 2^64 by omega),
      Nat.mod_eq_of_lt (show i+(j+1) < 2^64 by omega)]
    omega
  rw [if_neg small] at test
  exact ⟨_,test,⟨⟨h.toLive.checkedAt _ _ _,h.len,h.low,h.high,h.packet,h.stop,h.output,h.left,
    h.pos⟩,h.endAt,h.payload⟩,rfl⟩

theorem complete (h : Copying c s vs k i (width c i - 1)) :
    ∃ t, Route c s [ev c.d.a 60,ev c.d.a 64] t ∧ Loop c t vs (k+1) (i+width c i) ∧
      reg t 6 = field (model os) c i ∧ t.pc = atByte c.d.a.entry 84 := by
  have test := innerTest h.toLive h.pc h.pos h.endAt
  have count : width c i - 1 + 1 = width c i := Nat.sub_add_cancel (size _ _ _).1
  have cursor := h.pos
  rw [count] at test cursor
  have ge := Nat.le_refl (num (i+width c i)).toNat
  rw [if_pos ge] at test
  exact ⟨_,test,⟨h.toLive.checkedAt _ _ _,h.len,by have := h.beginAt;omega,h.fits,h.packet,h.stop,h.output,h.left,
    cursor⟩,h.payload,rfl⟩

theorem nextAcc (c : Call os) (i j : Nat) :
    (acc c i j <<< (8 : Nat)) ||| (inputByte c (i+(j+1))).zeroExtend 64 = acc c i (j+1) := by
  unfold acc
  rw [Vget.accumulator_succ]
  simp only [Vget.appendByte,inputByte,Args.byte,atByte,Vget.relativeAddress,BitVec.ofNat_add,BitVec.add_assoc]

theorem nextPos (i j : Nat) : num (i+(j+1))+1 = num (i+(j+1+1)) := by
  simp [num,BitVec.ofNat_add,BitVec.add_assoc]

end Quic.V3.ARM64
