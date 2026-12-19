import Proofs.QuicOnLossTimerRISCV64TimerAdmit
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

theorem timer_stack_address (e : Loaded l a) {j : Nat} (hj : j < 64) :
    ((buffers a).scratch .linuxRV).Contains
      ((buffers a).childSP .linuxRV - 64 + BitVec.ofNat 64 j) ∧
      ((buffers a).childSP .linuxRV - 64 + BitVec.ofNat 64 j).toNat < ((buffers a).fp .linuxRV).toNat := by
  let st := timerStack .linuxRV (buffers a)
  have valid : st.Valid := Nat.le_trans (timer_stack e.geometry).2.1.2 e.geometry.scratch
  have b : st.base = (buffers a).childSP .linuxRV - 64 := by rfl
  have size : st.size = 64 := by rfl
  rw [← b]
  exact timer_below e.geometry (offset_in valid (show inside st st.base st.size from
    ⟨Nat.le_refl _,Nat.le_refl _⟩) (by rw [size];omega))


end Quic.OnLossTimer.RISCV64
