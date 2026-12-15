import Expected.QuicSetLossTimerRFCX86_64Baseline
import Proofs.QuicSetLossTimerRFCBaseline
import Proofs.QuicSetLossTimerRFCX86_64Return
import Proofs.QuicSetLossTimerRFCX86_64Access

namespace Quic.SetLossTimer.RFC9002.X86_64
open Quic.PTOPeriod.Linked (Profile)
open Quic.SetLossTimer.RFC9002.Registered
open X86
open Quic.PTOPeriod (Event apart)
open Quic.PTOPeriod.X86_64 (ambient)

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

private theorem allowed {os} (a : Invocation os) (entry : Admitted a) :
    Permitted a (timerSchedule a.load.base a.cpu) := by
  have safe := access_equal a.load.base a.cpu
  refine ⟨safe,?_⟩
  intro e member
  obtain ⟨read,write⟩ := safe e member
  constructor
  · rintro ⟨p,n⟩ eq
    rw [eq] at read
    obtain ⟨rfl,h⟩ := read
    exact entry.read p h
  · rintro ⟨p,n⟩ eq
    rw [eq] at write
    obtain ⟨rfl,h⟩ := write
    exact entry.write p h

private theorem compute {os} (a : Invocation os) (entry : Admitted a) :
    ∃ t es, Witness (registered os) a t es := by
  obtain ⟨t,run,_,limit,pc,live,stack,status,bx,bp,r12,r13,extra,rest,value,after,_,store⟩ :=
    schedule_equal a.load.base a.cpu _ _ _ entry.initial
  have separate : Outside a.load.base (spaceBase a.load.base) (ptoBase a.load.base) a.load.ret := by
    have h := entry.layout.separateReturn
    cases os <;> exact h
  have bound : steps os.profile = 370 := by cases os <;> rfl
  refine ⟨t,_,?_,run,rfl,allowed a entry,?_,⟨live,stack,bx,bp,r12,r13,extra,rest⟩,
    congrArg some status,⟨value,after,store⟩⟩
  · change First (advance a.load.base) (fun s => some s.rip = some a.load.ret) a.cpu t
    simp only [Option.some.injEq]
    exact ⟨run.untilReturn separate,pc.trans entry.link⟩
  · rw [bound]
    exact limit

private theorem baselineFor (os : OS) : Quic.Baseline.Equal (requirements (registered os)) := by
  refine verify _ (fun a h => compute a h) (fun _ _ h => h.1) ?_
  intro a b ha hb same x y hx hy
  change Invocation os at a b
  change Admitted a at ha
  change Admitted b at hb
  change SameInputs a b at same
  obtain ⟨_,base,sp,conn,clock,readsEq⟩ := same
  have start := ha.initial
  rw [base] at start
  have h := publicTrace start hb.initial sp conn clock readsEq
  refine hx.trans (Eq.trans ?_ (h.trans hy.symm))
  rw [base]

theorem linux_baseline_equal : LinuxBaseline := baselineFor .linux
theorem windows_baseline_equal : WindowsBaseline := baselineFor .windows
theorem macos_baseline_equal : MacosBaseline := baselineFor .macos

end Quic.SetLossTimer.RFC9002.X86_64
