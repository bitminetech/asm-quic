import Expected.QuicTPIntRISCV64Baseline
import Proofs.QuicTPIntBaseline
import Proofs.QuicTPIntRISCV64Linked
import Proofs.QuicTPIntRISCV64Bounds
import Proofs.QuicTPIntRISCV64First
import Proofs.QuicTPIntRISCV64Trace

noncomputable section
namespace Quic.TPInt.RISCV64.RegisteredTarget
open Quic.TPInt.Registered
open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxHeartbeats 2400000

theorem total : Total model := by
  intro a
  change Call at a
  have e : CallEntry a.s a.load.base a.plan := admitCall a.grant
  obtain ⟨run,pc,sp,regs,out,_⟩ := call_equal a.load.base a.s a.plan e
  have seen := trace_equal.1 _ _ _ a.grant
  refine ⟨_,(callFuel a.plan,trace a.load.base a.plan),firstReturn a.away a.grant run,
    ⟨seen,e,a.grant.staged,rfl,rfl⟩,(bounds_equal _ _ _ e).2,⟨pc,sp,regs⟩,?_⟩
  have eq : tpWire a.plan e.validID e.validValue = (inputs a).wire := by
    simp only [tpWire,inputs,Inputs.wire,List.append_assoc]
  rw [eq] at out
  exact out

private theorem sameBase {s t b c p q} (eq : b = c)
    (g : CallGrant s b p) (h : CallGrant t c q) (pub : PublicEquivalent p q) :
    (callFuel p,trace b p) = (callFuel q,trace c q) := by
  subst c
  obtain ⟨obs,n⟩ := trace_equal.2 _ _ _ _ _ g h pub
  exact Prod.ext n obs

theorem publicTrace : Public model := by
  intro a b h t u x y l r
  change Call at a b
  exact l.execution.2.2.2.2.trans
    ((sameBase h.1 a.grant b.grant h.2).trans r.execution.2.2.2.2.symm)

theorem linux_baseline_equal : Quic.Baseline.Equal expected :=
  verify model linux_equal total publicTrace

end Quic.TPInt.RISCV64.RegisteredTarget
