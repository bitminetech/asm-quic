import Proofs.QuicOnAckRISCV64TimerFrame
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


open Quic.SetLossTimer (lossTimerOffset)
variable {h : TimerStart a s} {e : Loaded l a} {es : List TimerEvent} {m : Bytes}

theorem TimerResult.view (r : TimerResult h e u m es t) {slots} (v : Installed .linuxRV a.b m (bytes a s) slots) :
    Installed .linuxRV a.b (rearmed a.b m) (bytes a t) slots := by
  let value := (SetLossTimer.RFC9002.reference (timers a.b m)).2
  rcases r.output with ⟨_,_,_,before,outside,stored,_⟩

  apply v.timer (before := bytes a before) e.geometry
  · intro v free
    have safe : ¬ (timerCall h e u).privateBytes (a.physical v).toNat := by
      rintro ⟨j,hj,eq⟩
      have stk := timer_stack_address e hj
      have same := child_unique e (.inr stk) (BitVec.eq_of_toNat_eq eq.symm)
      exact free (same ▸ stk)
    have eq : before.mem[(a.physical v).toNat]? = s.mem[(a.physical v).toNat]? := outside.outside _ safe
    rw [bytes_address,bytes_address]
    unfold mappedRead
    rw [eq]
  · exact (bytes_mem_congr (a:=a) (s:=t)
      (t:=patch before (a.physical (a.b.connection + lossTimerOffset)) 8 value) stored).trans
      (store_bytes (s:=before) e (subvalid e.geometry.state e.geometry.timerWord) (timer_writable e) value)


end Quic.OnAck.RISCV64
