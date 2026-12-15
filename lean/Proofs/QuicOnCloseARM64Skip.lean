import Proofs.QuicOnCloseARM64Exit

namespace Quic.OnClose.ARM64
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
open Quic.Lookup.ARM64 (reg)
set_option linter.unusedSimpArgs false
variable (c)

def bypassTrace := testTrace c ++ if c.d.d.v.answer = 0 then [] else gateTrace c

theorem highRegs (h : Back c t es) (i : BitVec 5) (lo : 18 ≤ i.toNat) (hi : i.toNat < 29) :
    t.regs.read i = c.s.regs.read i := by
  have abi : Lookup.ARM64.ABI (invoked c) t := h.run.abi
  have eq : t.regs.read i = (launch c).regs.read i := abi.2.2.2.2 i lo
  rw [eq]
  simp [launch,outArg,handleArg,stored,spill,stateArg,eventArg,baseArg,start,set,
    State.setPC,State.advancePC,State.writeReg64,State.setMem,RegFile.read,RegFile.write,
    show i ≠ 29#5 by bv_omega,show i ≠ 30#5 by bv_omega,show i ≠ 0#5 by bv_omega,
    show i ≠ 1#5 by bv_omega,show i ≠ 2#5 by bv_omega,show i ≠ 9#5 by bv_omega]

theorem bypass (h : Back c t es) (no : ¬ c.d.active) :
    ∃ u, Route c t (bypassTrace c) u ∧ Returning c u ∧ u.mem = t.mem := by
  have abi : Lookup.ARM64.ABI (invoked c) t := h.run.abi
  have good := Private.kept (after c h)
  have fp := good.readable _ _ (c.read c.d.stack (by simp) _ _
    (c.loans.localRead (i := 0) (n := 8) (by cases os <;> decide)))
  simp only [atByte,BitVec.add_zero] at fp
  have lr : t.mem.canRead (c.d.base+8) 8 = true := good.readable _ _
    (c.read c.d.stack (by simp) _ _ (c.loans.localRead (i := 8) (by cases os <;> decide)))
  have zero : reg t 0 = 0 := Option.some.inj h.run.result.1
  have regs := highRegs c h
  by_cases z : c.d.d.v.answer = 0
  · refine ⟨tested c t,?_,⟨callerImage good,abi.1,if_pos z,abi.2.2.1,⟨fp,lr⟩,
      (reloaded c h).1,(reloaded c h).2.1,abi.2.2.2.1,?_,zero⟩,rfl⟩
    · rw [bypassTrace,if_pos z,List.append_nil];exact testRun c h
    · intro i lo hi
      simp [tested,pair,State.setPC,State.advancePC,State.writeReg64,RegFile.read,RegFile.write,
        show i ≠ 9#5 by bv_omega,show i ≠ 10#5 by bv_omega]
      exact regs i lo hi
  · have bad : ¬ c.d.selected.state.toNat < 3 := fun v => no ⟨z,v⟩
    refine ⟨gated c t,?_,⟨callerImage good,abi.1,if_neg bad,abi.2.2.1,⟨fp,lr⟩,
      (reloaded c h).1,(reloaded c h).2.1,abi.2.2.2.1,?_,zero⟩,rfl⟩
    · rw [bypassTrace,if_neg z];exact .append (testRun c h) (gateRun c h z)
    · intro i lo hi
      simp [gated,compared,lifecycle,found,set,tested,pair,State.setPC,State.setPState,
        State.advancePC,State.writeReg64,RegFile.read,RegFile.write,show i ≠ 9#5 by bv_omega,
        show i ≠ 10#5 by bv_omega,show i ≠ 11#5 by bv_omega]
      exact regs i lo hi

end Quic.OnClose.ARM64
