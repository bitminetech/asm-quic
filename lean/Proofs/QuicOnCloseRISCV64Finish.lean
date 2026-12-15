import Proofs.QuicOnCloseRISCV64Plan
import Proofs.QuicConnCloseRISCV64Baseline

noncomputable section
namespace Quic.OnClose.RVBody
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

open Quic.Lookup.RVBody (viewEq move_into)
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

variable (c : Call)


theorem dispatch (arg : Invocation) : Dispatch model arg (schedule arg.parent) := by
  let c := arg.parent
  obtain ⟨t,xs,h⟩ := entered c
  have prefixRun : Route c c.g.s (beginning c ++ xs) t :=
    .append (setupRun c).1 h.path
  by_cases yes : c.g.d.active
  · have g := arg.installed yes
    obtain ⟨s,p⟩ := gatedRun c h yes.1
    have r := passed c h p yes
    have args := inputs c arg.node h p yes
    have path := prefixRun.append (reached c h p yes).1
    refine .forward (s := launchClose c s) (xs := xs) yes h.nested path
      ⟨path.first,.inr r.pc⟩ r.pc (closeEntry c arg.node g yes r) (viewPublic c r args)
      (long c h) ?_
    intro z ys run
    let v := ConnClose.RISCV64.expectedMemory (placement c) (transition c (launchClose c s))
    have mem : z.machine.mem = v.mem := Eq.mpr (congrFun run.2.2.1 v) rfl
    obtain ⟨f,frame,result⟩ := delivered c (t := z.machine) g yes r args mem (initialFrame c h p yes)
    have ret := resumed c h p yes g f frame run.2.2.2
    obtain ⟨last,abi⟩ := exitRun c ret
    exact ⟨finish c z.machine,last,⟨last.first,.inl abi.1⟩,abi.1,abi,frame,finalStatus c ret,result⟩
  · obtain ⟨s,path,r,mem⟩ := bypass c h yes
    obtain ⟨last,abi⟩ := exitRun c r
    have whole := prefixRun.append (path.append last)
    have result := inactive c (u := s) h yes mem
    have frame := r.kept.outside
    exact .bypass (xs := xs) (t := finish c s) yes h.nested whole ⟨whole.first,.inl abi.1⟩
      ⟨abi.1,abi,frame,finalStatus c r,result⟩ (short c h)

theorem equal : Quic.Baseline.Equal (requirements model) := by
  have checked : Quic.OnClose.Checked model := ConnClose.RISCV64.linux_baseline_equal
  exact baseline model (Lookup.RVBody.equal .connection) checked
    (fun arg => schedule arg.parent) (fun a b => sameSchedule a.parent b.parent)
    (fun arg => separate arg.parent) dispatch

end Quic.OnClose.RVBody
