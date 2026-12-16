import Proofs.QuicOnStreamResetRISCV64Input


noncomputable section
namespace Quic.OnStreamReset.RVBody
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
set_option maxHeartbeats 3500000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}

open Quic.Lookup.RVBody (scratch viewEq)
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

variable (c : Call)
open Quic.HeapFree.Registered (Event)

structure Returning (s : RAMMachine) : Prop where
  kept : Kept c s
  pc : s.regs.get? .PC = some (atByte c.g.d.entry 38)
  ptr : s.regs.get? .x2 = some c.g.d.base
  status : s.regs.get? .x10 = some 0
  link : mappedBytes (mapping c.g s) (c.g.d.base+24) 8 = c.g.d.ret
  output : Exact c.resources (memory c s)

theorem staleReturn (h : Back c t es) (p : Tested c t s) (no : c.g.d.d.v.answer = 0) :
    Returning c s := by
  refine ⟨p.kept,?_,p.ptr,p.status,?_,?_⟩
  · simpa only [branchSite,if_pos no] using p.pc
  · rw [mappedEq c p.mem];exact savedLink c h
  · rw [memoryEq c p.mem];exact staleResult c h no

theorem liveReturn (h : Back c t es) (p : Tested c t s) (pre : Kept c (send c s))
    (a : Arrival c.g.d c.g.physical (resetSeal c.g) (send c s)) {ys : List Event}
    (v : Visit c.resources c.g.physical (resetSeal c.g) (send c s) ys u) :
    Returning c u := by
  have kept : Kept c u := by
    refine ⟨?_,fun i hi => (pre.footprint i hi).trans (v.stable.2 _ (.inl hi)),?_,pre.retains.trans v.stable.retains⟩
    · intro r no x y
      exact (v.stable.1 r no).symm.trans (pre.regs r no x y)
    · intro i outside
      exact (v.stable.2 _ (.inr (fun w bad => outside w (.inr bad)))).symm.trans (pre.outside i outside)
  refine ⟨kept,v.pc.trans (congrArg some (resetLink c)),?_,v.status,?_,v.exactResult⟩
  · rw [← v.stable.1 .x2 (by simp [StreamResetLocal.RISCV64.LocalScratch,ScratchRegister]),a.sp,resetStack]
  · have mem : (send c s).mem = t.mem := p.mem
    rw [← savedLink c h,← mappedEq c mem]
    apply viewEq
    intro i hi
    have frozenWord : resetSeal c.g (c.g.physical (atByte (c.g.d.base+24) i)).toNat := by
      right
      intro w bad eq
      have eq' := c.grants.writeInjective _ (top c).1 w i hi (BitVec.eq_of_toNat_eq eq)
      apply bad
      rw [← eq']
      exact c.grants.loans.saved (i := 24) (j := i) (by change 24 + i < 32;omega)
    exact congrArg (fun z => Option.getD z 0) (v.stable.2 _ frozenWord).symm

end Quic.OnStreamReset.RVBody
