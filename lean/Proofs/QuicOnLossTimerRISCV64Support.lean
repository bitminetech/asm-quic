import Proofs.QuicOnLossTimerRISCV64Outcome
import Expected.QuicOnLossTimerRISCV64Children
import Proofs.QuicOnLossTimerWords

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
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


variable (a : Invocation) (z : Environment a)

theorem spaceSupport : SupportsSpace a (children a z) CallLog.space where
  raw _ _ := Iff.rfl
  witnessed k _ _ _ run bound area := ⟨k.index,run,bound,area⟩

theorem detectorSupport : SupportsDetect a z.detect (children a z) CallLog.detect where
  raw _ _ := Iff.rfl
  witnessed _ _ _ run := run

theorem tidySupport : SupportsTidy a (children a z) CallLog.tidy where
  raw _ _ := Iff.rfl
  witnessed _ grant back _ := ⟨grant,back⟩

theorem timerSupport : SupportsTimer a (children a z) CallLog.timer where
  raw _ _ := Iff.rfl
  witnessed := by
    intro k l s t m es u h e env _ res
    exact ⟨k,timerCall h e u,rfl,h.enter_timer e env,res.run,res.access,res.plan,res.bound⟩

theorem periodSupport : SupportsPeriod a (children a z) CallLog.period where
  raw _ _ := Iff.rfl
  witnessed x _ _ _ log := ⟨x,log⟩

theorem unackedSupport : SupportsUnacked a z.unacked (children a z) CallLog.unacked where
  raw _ _ := Iff.rfl
  witnessed q r _ _ _ log := ⟨q,r,log⟩

end Quic.OnLossTimer.RISCV64
