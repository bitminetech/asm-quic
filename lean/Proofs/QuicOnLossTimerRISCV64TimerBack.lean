import Proofs.QuicOnLossTimerRISCV64TimerEffect
import Proofs.QuicOnLossTimerTimerInputs
import Expected.QuicOnLossTimerRISCV64TimerEnv
import Expected.QuicOnLossTimerRISCV64TimerRun

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : ArmSite} {u : TimerPlacement a.calls k}


open Quic.SetLossTimer (lossTimerOffset)
variable {h : TimerStart a k s} {e : Loaded l a} {es : List TimerEvent} {m : Bytes}

structure TimerSaved (a : Invocation) (s : RAMMachine) : Prop where
  bank : Saved a (bytes a s)

def timerNext (k : ArmSite) := callOffset .linuxRV k.index + Quic.Put24.Contract.Profile.callLength .linuxRV

theorem TimerResult.back (r : TimerResult h e u m es t) (c : TimerSaved a s) :
    Base a t (timerNext k) := by
  have wr := r.frame
  have spill : Spill (saveBase a.b) (saved a) (bytes a t) := by
    apply timer_spill e.geometry (save_cell e) _ c.bank
    · exact wr
    · intro i hi
      change i < 10 at hi
      have cell := e.geometry.frameSlot (n := 8) (save_position a i)
        (by rw [show Registered.frame .linuxRV = 144 by rfl]; omega)
        (by decide) (by omega)
      rw [cell.2.1]
      exact Nat.le_add_right _ _
  have frame : Framed a t := ⟨r.fixed,fun v free =>
    (wr v (fun hit => (timer_allowed hit).elim free.1 free.2)).trans (h.writes.2 v free)⟩
  refine ⟨⟨?_,r.fixed⟩,?_,spill,frame⟩
  · rw [e.caller,← e.entry];exact r.pc
  exact r.abi.1.trans (congrArg some (BitVec.sub_zero _))

end Quic.OnLossTimer.RISCV64
