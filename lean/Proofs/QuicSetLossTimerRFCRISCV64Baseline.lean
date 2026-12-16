import Expected.QuicSetLossTimerRFCRISCV64Baseline
import Proofs.QuicSetLossTimerRFCBaseline
import Proofs.QuicSetLossTimerRFCRISCV64First
import Proofs.QuicSetLossTimerRFCRISCV64Transaction
import Proofs.QuicSetLossTimerRFCRISCV64Timing

noncomputable section
namespace Quic.SetLossTimer.RFC9002.RISCV64
open Quic.PTOPeriod.Linked (Profile)
open Quic.SetLossTimer.RFC9002.Registered
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

private theorem compute {os} (a : Invocation os) (entry : Admitted a) :
    ∃ t es, Witness (registered os) a t es := by
  obtain ⟨platform,physical⟩ := entry.access
  obtain ⟨es,m,t,run,schedule,access,pc,stack,status,saved,before,store,frame,words⟩ :=
    timer_transaction_equal a.load.base a.stack a.conn a.clock a.out a.cfg a.cpu
      entry.pc entry.sp entry.arg entry.now platform a.lease a.privateBytes physical
  have separate : Outside a.load.base (spaceEntry a.load.base) (periodEntry a.load.base) a.load.ret := by
    have h := entry.layout.separateReturn
    unfold spaceEntry
    rw [BitVec.sub_eq_add_neg]
    cases os
    exact h
  have bound : steps os.profile = 390 := by cases os <;> rfl
  refine ⟨t,es,⟨run.untilReturn separate,pc.trans entry.link⟩,run,schedule,access,?_,
    ⟨stack,run.kept,saved⟩,status,?_,?_,frame,m,before,store,fun i hi => (words i hi).1⟩
  · rw [bound]
    exact timer_timing_equal _ _ _ _ _ _ schedule
  · intro i hi
    rw [entry.contiguous i hi]
    exact (words i hi).2
  · intro r hr addr within outside
    obtain ⟨privateApart,timerApart⟩ := entry.distinct r hr addr within
    apply frame.outside
    rintro (bad | ⟨j,hj,eq⟩)
    · exact privateApart bad
    · exact outside j hj (timerApart j hj eq)

private theorem baselineFor (os : OS) : Quic.Baseline.Equal (requirements (registered os)) := by
  refine verify _ (fun a h => compute a h) (fun _ _ h => h.1) ?_
  intro a b _ _ same x y hx hy
  change Invocation os at a b
  change SameInputs a b at same
  obtain ⟨cfg,base,stack,conn,clock⟩ := same
  change TimerSchedule a.load.base (a.stack - 64) a.conn a.clock a.cfg x at hx
  rw [base,stack,conn,clock,cfg] at hx
  exact timer_public_trace _ _ _ _ _ _ _ hx hy

theorem linux_baseline_equal : LinuxBaseline := baselineFor .linux

end Quic.SetLossTimer.RFC9002.RISCV64
