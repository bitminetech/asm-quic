import Proofs.QuicStreamDropX86CalleeTrace
import Proofs.QuicStreamFreeX86Control
import Proofs.QuicStreamFreeX86Fetch
import Proofs.QuicStreamFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.X86_64

open X86
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.HeapAlloc (Heap Block)

theorem heap_steps (e : Loaded load a) {es : List Event}
    (run : Quic.HeapFree.X86_64.Steps (buffers a).heapEntry es s t)
    (head : ∀ event rest, es = event :: rest → event.pc = (buffers a).heapEntry → check a .heap s)
    (tail : ∀ event ∈ es.tail, event.pc ≠ (buffers a).heapEntry) : Runs a es s t := by
  induction run with
  | nil s => exact .nil s
  | @next s t off ins es site pc live fetch rest ih =>
    have small := Quic.HeapFree.X86_64.site_bound site
    have length := (sizes os (buffers a)).heap
    refine .cons (part := .heap) (congrArg some pc)
      (e.geometry.site .heap (d := off) (by omega)) ⟨live,ins,fetch,?_,rfl⟩ ?_ (ih ?_ ?_)
    · change Quic.HeapFree.X86_64.observe _ _ s =
        Quic.HeapFree.X86_64.observe _ (s.rip - (buffers a).heapEntry).toNat s
      rw [pc]
      unfold Quic.HeapFree.X86_64.addr
      rw [site_offset (by omega)]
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
    (run : Quic.HeapFree.X86_64.Steps (buffers a).heapEntry
      (Quic.HeapFree.X86_64.releaseTrace (heapArgs (buffers a) rx) h b) s t) :
    Runs a (Quic.HeapFree.X86_64.releaseTrace (heapArgs (buffers a) rx) h b) s t :=
  heap_steps e run (fun _ _ _ _ => ok) (Quic.StreamDrop.X86_64.callee_trace_away _ h b)

end Quic.StreamFree.X86_64
