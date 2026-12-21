import Proofs.QuicOnAckRISCV64TimerAdmit
import Proofs.QuicOnAckTimerInputs
import Expected.QuicOnAckRISCV64TimerEnv
import Expected.QuicOnAckRISCV64TimerRun

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

open Quic.StreamFree.Registered (readsImage)
open Quic.OnLossTimer.Registered (timer_slot timer_slots publicSlots public_slot_bounds match_public)
open Quic.RISCV64.WordRAM

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {u : TimerPlacement a.calls}

theorem timer_stack_address (e : Loaded l a) {j : Nat} (hj : j < 64) :
    ((buffers a).scratch .linuxRV).Contains
      (childSP .linuxRV (buffers a) - 64 + BitVec.ofNat 64 j) ∧
      (childSP .linuxRV (buffers a) - 64 + BitVec.ofNat 64 j).toNat < ((buffers a).fp .linuxRV).toNat := by
  let st := timerStack .linuxRV (buffers a)
  have valid : st.Valid := Nat.le_trans (timer_stack e.geometry).2.1.2 e.geometry.scratch
  have b : st.base = childSP .linuxRV (buffers a) - 64 := by rfl
  have size : st.size = 64 := by rfl
  rw [← b]
  exact timer_below e.geometry (offset_in valid (show inside st st.base st.size from
    ⟨Nat.le_refl _,Nat.le_refl _⟩) (by rw [size];omega))


end Quic.OnAck.RISCV64
