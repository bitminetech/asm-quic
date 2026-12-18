import Proofs.QuicFrameCloseRISCV64DrainEntry
import Proofs.QuicConnDrainRISCV64Baseline
import Proofs.QuicV3RISCV64Equal
noncomputable section
namespace Quic.FrameClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

theorem coverageChecked : coverage := by
  exact ⟨Quic.V3.RVBody.linux_equal,Quic.ConnDrain.RISCV64.linux_baseline_equal⟩

theorem drainUnique {u : RAMMachine} {es fs : List ConnDrain.Registered.Event}
    (x : drainHistory a s t es) (y : drainHistory a s u fs) : es = fs ∧ t = u := by
  have eq := Quic.ConnDrain.RISCV64.historyUnique (l := a.calls.drain)
    (s := (drainState a s)) (t := (drainState a t)) (u := (drainState a u)) (a := es) (b := fs) x y
  exact ⟨eq.1.symm,eq.2⟩

theorem runDrain (e : Loaded load a) (d : DrainLease a) (h : DrainReady a s) :
    ∃ es t, Route engine .linuxRV a.b (children a) [.drain es] s t ∧
      drainWitness a s t es ∧ es.length ≤ 82 := by
  have cov := coverageChecked
  have entry := drainEntry e d h
  have bound : ConnDrain.Registered.callBound Quic.ConnDrain.RISCV64.model := cov.2.calleePreconditions
  obtain ⟨es,v,run,calls⟩ := bound a.calls.drain (drainState a s) entry
  let t := v.machine
  have history : drainHistory a s t es := run.2.1
  have witness : drainWitness a s t es := ⟨entry,⟨run.1,history,run.2.2⟩,calls⟩
  refine ⟨es,t,.call .drain ?_ ⟨es,history⟩ ⟨cov,witness⟩ ?_,witness,?_⟩
  · exact h.pc
  · intro u other
    obtain ⟨fs,path⟩ := other
    exact (drainUnique history path).2
  · obtain ⟨fs,u,checked,limit⟩ := cov.2.terminationAndBounds a.calls.drain (drainState a s) entry
    have observed : drainHistory a s u.machine fs := checked.2.1
    rw [(drainUnique history observed).1]
    exact Nat.le_trans limit (by decide)

end Quic.FrameClose.RISCV64
