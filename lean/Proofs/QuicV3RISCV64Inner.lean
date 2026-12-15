import Proofs.QuicV3RISCV64Lead

noncomputable section
namespace Quic.V3.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs Agrees)
open Quic.SetLossTimer.RFC9002 (Prefix First)
open Quic.StreamLoss.RVBody (executeBody Site)
set_option maxRecDepth 23000
set_option maxHeartbeats 2200000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}

set_option linter.unusedSimpArgs false
variable {vs : List Address} {i k j : Nat}

structure Partial (c : Call) (s : RAMMachine) (vs : List Address) (k i j : Nat) : Prop
    extends Loop c s vs (k+1) (i+(j+1)) where
  endAt : s.regs.get? .x14 = some (num (i+width c i))
  payload : s.regs.get? .x15 = some (acc c i j)

theorem again (h : Copying c s vs k i j) (lt : j+1 < width c i) :
    ∃ t, Route c s [ev c.g.d.a 46] t ∧ Partial c t vs k i j ∧ t.regs.get? .PC = some (atByte c.g.d.a.entry 50) := by
  have test := innerTest h.toLive h.pc h.pos h.endAt
  have fits := h.fits
  have cap := c.g.d.cap
  have small : ¬ (num (i+width c i)).toNat ≤ (num (i+(j+1))).toNat := by
    simp only [num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i+width c i < 2^64 by omega),
      Nat.mod_eq_of_lt (show i+(j+1) < 2^64 by omega)]
    omega
  rw [jumped,decide_eq_false small,if_neg (by decide : ¬ false = true)] at test
  refine ⟨_,test,⟨⟨h.toLive.phasePC 50,h.len,h.low,h.high,?_,?_,?_,?_,?_⟩,?_,?_⟩,read_put _ _ _⟩
  all_goals simp (disch := decide) only [phase,setReg,read_put_other,h.packet,h.stop,h.output,h.left,
    h.pos,h.endAt,h.payload]

theorem complete (h : Copying c s vs k i (width c i - 1)) :
    ∃ t, Route c s [ev c.g.d.a 46] t ∧ Loop c t vs (k+1) (i+width c i) ∧
      t.regs.get? .x15 = some (field model c i) ∧ t.regs.get? .PC = some (atByte c.g.d.a.entry 68) := by
  have test := innerTest h.toLive h.pc h.pos h.endAt
  have count : width c i - 1 + 1 = width c i := Nat.sub_add_cancel (size _ _ _).1
  have cursor := h.pos
  rw [count] at test cursor
  have ge := Nat.le_refl (num (i+width c i)).toNat
  rw [jumped,decide_eq_true ge,if_pos rfl] at test
  refine ⟨_,test,⟨h.toLive.taken 50 68,h.len,?_,h.fits,?_,?_,?_,?_,?_⟩,?_,read_put _ _ _⟩
  · have := h.beginAt;omega
  all_goals simp (disch := decide) only [phase,setReg,read_put_other,h.packet,h.stop,h.output,h.left,cursor]
  exact h.payload

theorem nextAcc (c : Call) (i j : Nat) :
    (acc c i j <<< (8 : Nat)) ||| (inputByte c (i+(j+1))).zeroExtend 64 = acc c i (j+1) := by
  unfold acc
  rw [Vget.accumulator_succ]
  simp only [Vget.appendByte,inputByte,Args.byte,atByte,Vget.relativeAddress,BitVec.ofNat_add,BitVec.add_assoc]

theorem nextPos (i j : Nat) : num (i+(j+1))+1 = num (i+(j+1+1)) := by
  simp [num,BitVec.ofNat_add,BitVec.add_assoc]

end Quic.V3.RVBody
