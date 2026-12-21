import Proofs.QuicV3RISCV64Exit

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

theorem empty (h : Ready c s vs (k+1) i) (endAt : i = c.g.d.a.stop) :
    ∃ t, Route c s (blocks c.g.d.a).empty t ∧ ReturnedWith withRegisters c t 2 := by
  have path := cursorTest h.toLive h.pc h.pos h.stop
  have ge : (num c.g.d.a.stop).toNat ≤ (num i).toNat := by rw [endAt];exact Nat.le_refl _
  rw [jumped,decide_eq_true ge,if_pos rfl] at path
  obtain ⟨t,last,out,_⟩ := reject (h.toLive.taken 12 86) (read_put _ _ _)
  exact ⟨t,path.append last,out⟩

theorem present (h : Ready c s vs (k+1) i) (ok : i < c.g.d.a.stop) :
    ∃ t, Route c s [ev c.g.d.a 8] t ∧
      Loop c t vs (k+1) i ∧ t.regs.get? .PC = some (atByte c.g.d.a.entry 12) := by
  have path := cursorTest h.toLive h.pc h.pos h.stop
  have lt : ¬ (num c.g.d.a.stop).toNat ≤ (num i).toNat := by
    have cap := c.g.d.cap
    simp only [num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt cap,Nat.mod_eq_of_lt (Nat.lt_trans ok cap)]
    omega
  rw [jumped,decide_eq_false lt,if_neg (by decide : ¬ false = true)] at path
  refine ⟨_,path,⟨h.toLive.phasePC 12,h.len,h.low,h.high,?_,?_,?_,?_,?_⟩,read_put _ _ _⟩
  all_goals simp (disch := decide) only [phase,setReg,read_put_other,h.packet,h.stop,h.output,h.left,h.pos]

end Quic.V3.RVBody
