import Proofs.QuicStreamDropARM64CalleeTrace
import Proofs.QuicStreamFreeARM64Control
import Proofs.QuicStreamFreeARM64Fetch
import Proofs.QuicStreamFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.ARM64

open Arm64
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.HeapAlloc (Heap Block)

theorem heap_steps (e : Loaded load a) {es : List Event}
    (run : Quic.HeapFree.ARM64.Steps (buffers a).heapEntry es s t)
    (head : ∀ event rest, es = event :: rest → event.pc = (buffers a).heapEntry → check a .heap s)
    (tail : ∀ event ∈ es.tail, event.pc ≠ (buffers a).heapEntry) : Runs a es s t := by
  induction run with
  | nil s => exact .nil s
  | @next s u t i es pc step rest ih =>
    have small : i.val < 60 := i.isLt
    have length := (sizes os (buffers a)).heap
    refine .cons (part := .heap) (congrArg some pc)
      (e.geometry.site .heap (d := 4 * i.val) (by omega)) ⟨step, ?_⟩ ?_ (ih ?_ ?_)
    · change Quic.HeapFree.ARM64.observe _ _ s =
        Quic.HeapFree.ARM64.observe _ ((s.pc - (buffers a).heapEntry).toNat / 4) s
      rw [pc, site_offset (by omega), Nat.mul_div_cancel_left _ (by decide)]
      rfl
    · intro atEntry
      exact head _ _ rfl (pc.symm.trans atEntry) atEntry
    · intro event xs eq same
      subst es
      exact False.elim (tail event List.mem_cons_self same)
    · intro event mem
      exact tail event (List.mem_of_mem_tail mem)

theorem heap_path (e : Loaded load a) (ok : check a .heap s)
    {rx : Bool} {n : Nat} {m : Bytes} {h : Heap m n} {b : Block}
    (run : Quic.HeapFree.ARM64.Steps (buffers a).heapEntry
      (Quic.HeapFree.ARM64.releaseTrace (heapArgs (buffers a) rx) h b) s t) :
    Runs a (Quic.HeapFree.ARM64.releaseTrace (heapArgs (buffers a) rx) h b) s t :=
  heap_steps e run (fun _ _ _ _ => ok) (Quic.StreamDrop.ARM64.callee_trace_away _ h b)

end Quic.StreamFree.ARM64
