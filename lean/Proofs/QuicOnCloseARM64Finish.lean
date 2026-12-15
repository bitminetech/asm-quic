import Proofs.QuicOnCloseARM64Plan
import Proofs.QuicConnCloseARM64Baseline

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


theorem dispatch (arg : Invocation os) : Dispatch (model os) arg (schedule arg.parent) := by
  let c := arg.parent
  obtain ⟨t,xs,h⟩ := entered (ready c)
  have prefixRun : Route c c.s (setup c.d ++ xs) t :=
    .append (setupRun c) h.path
  by_cases yes : c.d.active
  · have g := arg.installed yes
    have r := passed c h yes
    have args := inputs c arg.node h yes
    have path := prefixRun.append (reached c h yes).1
    refine .forward (s := launchClose c t) (xs := xs) yes h.nested path
      ⟨path.first,.inr r.pc⟩ r.pc (closeEntry c arg.node g yes r) (viewPublic c r args)
      (long c h) ?_
    intro z ys run
    obtain ⟨f,frame,result⟩ := delivered c (t := z) yes r args run.2.2.1
    have preserved := run.2.2.2
    have ret := resumed c h yes f preserved
    obtain ⟨last,abi⟩ := exitRun c ret
    exact ⟨finish c z,last,⟨last.first,.inl abi.2.1⟩,abi.2.1,abi,frame,finalStatus c ret,result⟩
  · obtain ⟨s,path,r,mem⟩ := bypass c h yes
    obtain ⟨last,abi⟩ := exitRun c r
    have whole := prefixRun.append (path.append last)
    have keep : Private c s := by
      unfold Private
      rw [mem]
      exact after c h
    obtain ⟨frame,result⟩ := inactive c yes keep
    exact .bypass (xs := xs) (t := finish c s) yes h.nested whole ⟨whole.first,.inl abi.2.1⟩
      ⟨abi.2.1,abi,frame,finalStatus c r,result⟩ (short c h)

theorem equal (os : OS) : Quic.Baseline.Equal (requirements (model os)) := by
  have checked : Quic.OnClose.Checked (model os) := by
    cases os with
    | linux => exact ConnClose.ARM64.linux_baseline_equal
    | windows => exact ConnClose.ARM64.windows_baseline_equal
    | macos => exact ConnClose.ARM64.macos_baseline_equal
  exact baseline (model os) (Lookup.ARM64.equal os .connection) checked
    (fun arg => schedule arg.parent) (fun a b => sameSchedule a.parent b.parent)
    (fun arg => separate arg.parent) dispatch

end Quic.OnClose.ARM64
