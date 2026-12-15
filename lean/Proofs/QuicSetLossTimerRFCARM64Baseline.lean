import Expected.QuicSetLossTimerRFCARM64Baseline
import Proofs.QuicSetLossTimerRFCBaseline
import Proofs.QuicSetLossTimerRFCARM64Observed
import Proofs.QuicSetLossTimerRFCARM64Determinism
import Proofs.QuicSetLossTimerRFCARM64Return

namespace Quic.SetLossTimer.RFC9002.ARM64
open Quic.PTOPeriod.Linked (Profile)
open Quic.SetLossTimer.RFC9002.Registered
open Arm64
open Quic.SetLossTimer.ARM64 (Event)
open Quic.PTOPeriod.ARM64 (ptr)

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

private theorem compute {os} (a : Invocation os) (entry : Admitted a) :
    ∃ t es, Witness (registered os) a t es := by
  obtain ⟨m,t,run,limit,access,store,value,pc,stack,live,status,r19,r20,r21,r22,r29,r30,
    before,after,timer,clock,_⟩ := timer_observed_equal a.load.base a.cpu entry.initial a.lease
  have separate : Outside a.load.base (spaceBase a.load.base) (ptoBase a.load.base) a.load.ret := by
    have h := entry.layout.separateReturn
    cases os <;> exact h
  have bound : steps os.profile = 365 := by cases os <;> rfl
  refine ⟨t,_,?_,run,rfl,access,?_,⟨stack,live,run.kept,r19,r20,r21,r22,r29,r30⟩,
    congrArg some status,⟨value,after,clock,m,store,before,timer⟩⟩
  · have path := run.untilReturn separate
    change First advance (fun s => some s.pc = some a.load.ret) a.cpu t
    simp only [Option.some.injEq]
    exact ⟨path,pc.trans entry.link⟩
  · rw [bound]
    exact limit

private theorem baselineFor (os : OS) : Quic.Baseline.Equal (requirements (registered os)) := by
  refine verify _ (fun a h => compute a h) (fun _ _ h => h.1) ?_
  intro a b ha _ same x y hx hy
  change Invocation os at a b
  change Admitted a at ha
  change SameInputs a b at same
  obtain ⟨cfg,base,sp,conn,clock⟩ := same
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,publicRun⟩ :=
    timer_observed_equal a.load.base a.cpu ha.initial a.lease
  exact hx.trans ((publicRun b.cpu sp conn clock cfg).trans (by rw [base]; exact hy.symm))

theorem linux_baseline_equal : LinuxBaseline := baselineFor .linux
theorem windows_baseline_equal : WindowsBaseline := baselineFor .windows
theorem macos_baseline_equal : MacosBaseline := baselineFor .macos

end Quic.SetLossTimer.RFC9002.ARM64
