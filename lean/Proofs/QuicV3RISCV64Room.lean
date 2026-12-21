import Proofs.QuicV3RISCV64Width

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

theorem reached (h : Ready c s vs (k+1) i) (ok : i < c.g.d.a.stop) :
    ∃ t, Route c s [ev c.g.d.a 8, ev c.g.d.a 12, load c.g.d.a 16 (c.g.d.a.byte i) 1, ev c.g.d.a 20, ev c.g.d.a 24, ev c.g.d.a 26, ev c.g.d.a 30] t ∧
      Selected c t vs (k+1) i ∧ t.regs.get? .PC = some (atByte c.g.d.a.entry 34) := by
  obtain ⟨u,path,ready,pc⟩ := present h ok
  obtain ⟨byteRun,got,atBytePC⟩ := headByte ready pc ok
  obtain ⟨v,last,out,next⟩ := select got atBytePC (by simp (disch := decide) only [byteState,write,phase,setReg,read_put_other,read_put])
  exact ⟨v,(path.append byteRun).append last,out,next⟩

theorem room (c : Call) (i : Nat) (ok : i ≤ c.g.d.a.stop) :
    (num c.g.d.a.stop - num i).toNat < (num (width c i)).toNat ↔ c.g.d.a.stop < i + width c i := by
  have cap := c.g.d.cap
  have bound : width c i ≤ 8 := (size _ _ _).2
  simp only [num,BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt cap,
    Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt (show width c i < 2^64 by omega)]
  omega

theorem shortRun (h : Ready c s vs (k+1) i) (ok : i < c.g.d.a.stop)
    (bad : c.g.d.a.stop < i + width c i) :
    ∃ t, Route c s ((blocks c.g.d.a).short i) t ∧ ReturnedWith withRegisters c t 2 := by
  obtain ⟨u,path,out,pc⟩ := reached h ok
  have test := roomTest out.toLive pc out.avail out.span
  have lt := (room c i h.high).mpr bad
  rw [jumped,decide_eq_true lt,if_pos rfl] at test
  obtain ⟨t,last,result,_⟩ := reject (out.toLive.taken 38 86) (read_put _ _ _)
  exact ⟨t,(path.append test).append last,result⟩

theorem enough (h : Ready c s vs (k+1) i) (fits : i + width c i ≤ c.g.d.a.stop) :
    ∃ t, Route c s [ev c.g.d.a 8, ev c.g.d.a 12, load c.g.d.a 16 (c.g.d.a.byte i) 1, ev c.g.d.a 20, ev c.g.d.a 24, ev c.g.d.a 26, ev c.g.d.a 30, ev c.g.d.a 34] t ∧ Selected c t vs (k+1) i ∧ t.regs.get? .PC = some (atByte c.g.d.a.entry 38) := by
  have pos : 1 ≤ width c i := (size _ _ _).1
  obtain ⟨u,path,out,pc⟩ := reached h (by omega)
  have test := roomTest out.toLive pc out.avail out.span
  have ge := mt (room c i h.high).mp (Nat.not_lt.mpr fits)
  rw [jumped,decide_eq_false ge,if_neg (by decide : ¬ false = true)] at test
  refine ⟨_,path.append test,⟨⟨out.toLive.phasePC 38,h.len,h.low,h.high,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩,read_put _ _ _⟩
  all_goals simp (disch := decide) only [phase,setReg,read_put_other,out.packet,out.stop,out.output,out.left,
    out.pos,out.first,out.span,out.avail]

end Quic.V3.RVBody
