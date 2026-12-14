import Expected.QuicTPIntARM64Baseline
import Proofs.QuicTPIntBaseline
import Proofs.QuicTPIntARM64Linked
import Proofs.QuicTPIntARM64Bounds
import Proofs.QuicTPIntARM64Path

namespace Quic.TPInt.ARM64.RegisteredTarget
open Quic.TPInt.Registered
open Arm64

set_option maxHeartbeats 2400000

theorem total (p : Profile) : Total (model p) := by
  intro a
  change Call p at a
  obtain ⟨o,observed⟩ := (trace_equal a.load.base).1 a.s a.entry
  obtain ⟨v,u,r,b,c,d,f,g,h,t,run,_⟩ := id observed
  refine ⟨t,o,firstReturn a.away run,⟨observed,v,u,r,b,c,d,f,g,h,run⟩,?_,?_,?_⟩
  · have bound : limit (registered p) = 768 := by cases p <;> rfl
    rw [bound]
    exact bounds_equal _ _ _ _ observed
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,pc,live,sp,regs,_⟩ := run
    exact ⟨pc,live,sp,regs⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,out,_⟩ := run
    unfold Matches
    dsimp only [model,inputs,Inputs.wire]
    split at out
    · rename_i h
      split
      case isFalse h' => exact (h' h).elim
      exact ⟨congrArg some out.2.1,out.2.2⟩
    · rename_i h
      split
      case isTrue h' => exact (h h').elim
      exact ⟨congrArg some out.2.1,out.2.2⟩

private theorem sameBase {x y s t} {a : CallEntry x s} {b : CallEntry y t} {o z}
    (eq : x = y) (h : PublicEquivalent s t)
    (l : CallObserved x s a o) (r : CallObserved y t b z) : o = z := by
  subst y
  exact (trace_equal x).2 s t a b o z h l r

theorem publicTrace (p : Profile) : Public (model p) := by
  intro a b h t u x y l r
  exact sameBase h.1 h.2 l.execution.1 r.execution.1

theorem linux_baseline_equal : Quic.Baseline.Equal (expected .linux) :=
  verify (model .linux) linked_equal (total .linux) (publicTrace .linux)

theorem macos_baseline_equal : Quic.Baseline.Equal (expected .macos) :=
  verify (model .macos) linked_equal (total .macos) (publicTrace .macos)

theorem windows_baseline_equal : Quic.Baseline.Equal (expected .windows) :=
  verify (model .windows) linked_equal (total .windows) (publicTrace .windows)

end Quic.TPInt.ARM64.RegisteredTarget
