import Proofs.QuicRecordSentTimerEffect
import Proofs.QuicRecordSentRISCV64TimerFrame

noncomputable section
namespace Quic.RecordSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.SetLossTimer (lossTimerOffset)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
variable {h : TimerReady a s} {e : Loaded load a} {es : List PTOPeriod.Event}


theorem TimerResult.view (r : TimerResult h e es t) (yes : a.x.eliciting) :
    View a.b (bytes a t) (placed a.b (original a) a.x.after) := by
  let value := SetLossTimer.RFC9002.choose a.x.timer
  have f := e.input.connField e.geometry (d := 2304) (by decide) (by decide)
  rcases r.output with ⟨_,_,_,before,outside,stored,_⟩

  apply timer_view (before := bytes a before) e.geometry e.input yes h.held.view
  · intro v free
    have safe : ¬ (timerCall h e).privateBytes (a.physical v).toNat := by
      rintro ⟨j,hj,eq⟩
      have stk := timer_stack_address e hj
      have same := child_unique e (.inr stk) (BitVec.eq_of_toNat_eq eq.symm)
      exact free (same ▸ stk)
    have eq : before.mem[(a.physical v).toNat]? = s.mem[(a.physical v).toNat]? := outside.outside _ safe
    rw [bytes_address,bytes_address]
    unfold mappedRead
    rw [eq]
  · exact (bytes_mem_congr (a:=a) (s:=t)
      (t:=patch before (a.physical (a.b.conn a.x + lossTimerOffset)) 8 value) stored).trans
      (store_bytes (s:=before) e (f.fit e.geometry) (timer_writable e) value)

end Quic.RecordSent.RISCV64
