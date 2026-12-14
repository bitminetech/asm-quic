import Expected.QuicTPIntX86_64Baseline
import Proofs.QuicTPIntBaseline
import Proofs.QuicTPIntX86_64Linked
import Proofs.QuicTPIntX86_64Bounds
import Proofs.QuicTPIntX86_64Path
import Proofs.QuicTPIntX86_64Trace
import Proofs.QuicTPIntX86_64Control

namespace Quic.TPInt.X86_64.RegisteredTarget
open Quic.TPInt.Registered
open X86

set_option maxHeartbeats 2400000

theorem total (p : Profile) : Total (model p) := by
  intro a
  change Call p at a
  obtain ⟨t,run,pc,sp,ms,df,bx,bp,r12,r13,r14,r15,out,mem⟩ := call_equal a.load.base a.s a.entry
  obtain ⟨pcs,control,le⟩ := bounds_equal _ _ _ _ run
  obtain ⟨obs,seen⟩ := trace_equal.1 _ _ _ _ run
  refine ⟨t,(pcs,obs),firstReturn a.away run pc,⟨run,control,seen⟩,?_,
    ⟨pc,sp,ms,df,bx,bp,r12,r13,r14,r15⟩,?_⟩
  · have bound : limit (registered p) = 320 := by cases p <;> rfl
    rw [bound]
    exact le
  · have eq : expectedWire a.s a.entry = (inputs a).wire := wireEncode (inputs a)
    unfold Matches
    dsimp only [model]
    rw [← eq]
    split at out
    · rename_i h
      rw [if_pos h] at mem
      rw [if_pos (show (inputs a).cap.toNat < (expectedWire a.s a.entry).length from h)]
      exact ⟨congrArg some out.1,mem,out.2⟩
    · rename_i h
      rw [if_neg h] at mem
      rw [if_neg (show ¬ (inputs a).cap.toNat < (expectedWire a.s a.entry).length from h)]
      exact ⟨congrArg some out.1,mem,out.2⟩

private theorem sameBase {x y s t u v} {a : CallEntry x s} {b : CallEntry y t} {o z : List Val × Trace}
    (eq : x = y) (h : PublicEquivalent s t)
    (l : CallControl x s u (expectedWire s a) o.1 ∧ Seen x s u o.2)
    (r : CallControl y t v (expectedWire t b) z.1 ∧ Seen y t v z.2) : o = z := by
  subst y
  exact Prod.ext (control_equal _ _ _ _ _ h _ _ _ _ l.1 r.1) (trace_equal.2 _ _ _ _ _ _ _ h l.2 r.2)

theorem publicTrace (p : Profile) : Public (model p) := by
  intro a b h t u x y l r
  exact sameBase (o := x) (z := y) h.1 h.2 l.execution.2 r.execution.2

theorem linux_baseline_equal : Quic.Baseline.Equal (expected .linux) :=
  verify (model .linux) linked_equal (total .linux) (publicTrace .linux)

theorem macos_baseline_equal : Quic.Baseline.Equal (expected .macos) :=
  verify (model .macos) linked_equal (total .macos) (publicTrace .macos)

theorem windows_baseline_equal : Quic.Baseline.Equal (expected .windows) :=
  verify (model .windows) linked_equal (total .windows) (publicTrace .windows)

end Quic.TPInt.X86_64.RegisteredTarget
