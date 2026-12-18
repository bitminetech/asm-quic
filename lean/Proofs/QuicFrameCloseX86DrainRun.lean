import Proofs.QuicFrameCloseX86DrainEntry
import Proofs.QuicConnDrainX86_64Baseline
import Proofs.QuicV3X86_64Equal
namespace Quic.FrameClose.X86_64

open X86
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

theorem coverageChecked (os : OS) : coverage os := by
  refine ⟨Quic.V3.X86_64.equal os,?_⟩
  cases os with
  | linux => exact Quic.ConnDrain.X86_64.linux_baseline_equal
  | windows => exact Quic.ConnDrain.X86_64.windows_baseline_equal
  | macos => exact Quic.ConnDrain.X86_64.macos_baseline_equal

theorem drainUnique {u : Cpu} {es fs : List ConnDrain.Registered.Event}
    (x : drainHistory a s t es) (y : drainHistory a s u fs) : es = fs ∧ t = u := by
  have eq := Quic.ConnDrain.X86_64.historyUnique (l := a.calls.drain)
    (s := (drainState a s)) (t := (drainState a t)) (u := (drainState a u)) (a := es) (b := fs) x y
  exact ⟨eq.1.symm,eq.2⟩

theorem runDrain (e : Loaded load a) (d : DrainLease a) (h : DrainReady a s) :
    ∃ es t, Route engine os.profile a.b (children a) [.drain es] s t ∧
      drainWitness a s t es ∧ es.length ≤ 82 := by
  have cov := coverageChecked os
  have entry := drainEntry e d h
  have bound : ConnDrain.Registered.callBound (Quic.ConnDrain.X86_64.model (timerProfile os.profile)) := cov.2.calleePreconditions
  obtain ⟨es,v,run,calls⟩ := bound a.calls.drain (drainState a s) entry
  let t := v.machine
  have history : drainHistory a s t es := run.2.1
  have witness : drainWitness a s t es := ⟨entry,⟨run.1,history,run.2.2⟩,calls⟩
  refine ⟨es,t,.call .drain ?_ ⟨es,history⟩ ⟨cov,witness⟩ ?_,witness,?_⟩
  · exact congrArg some h.pc
  · intro u other
    obtain ⟨fs,path⟩ := other
    exact (drainUnique history path).2
  · obtain ⟨fs,u,checked,limit⟩ := cov.2.terminationAndBounds a.calls.drain (drainState a s) entry
    have observed : drainHistory a s u.machine fs := checked.2.1
    rw [(drainUnique history observed).1]
    exact Nat.le_trans limit (by cases os <;> decide)

end Quic.FrameClose.X86_64
