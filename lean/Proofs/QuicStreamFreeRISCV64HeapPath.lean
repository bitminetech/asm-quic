import Proofs.QuicStreamDropRISCV64CalleeTrace
import Proofs.QuicStreamFreeRISCV64Control
import Expected.QuicStreamFreeRISCV64
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicStreamFreeRISCV64Fetch

noncomputable section
namespace Quic.StreamFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem heap_steps (e : Loaded load a) {es : List Event}
    (run : Quic.HeapFree.RISCV64.Steps (buffers a).heapEntry es s t)
    (head : ∀ event rest, es = event :: rest → event.pc = (buffers a).heapEntry → check a .heap s)
    (tail : ∀ event ∈ es.tail, event.pc ≠ (buffers a).heapEntry) : Runs a es s t := by
  induction run with
  | nil s => exact .nil s
  | @next s u t off es site pc step rest ih =>
    have small := Quic.HeapFree.RISCV64.site_bound site
    refine .cons (part := .heap) pc (e.geometry.site .heap (d := off)
      (by change off < 196; omega)) ⟨step,_,pc,?_⟩ ?_ (ih ?_ ?_)
    · change Quic.HeapFree.RISCV64.observe _ off s =
        Quic.HeapFree.RISCV64.observe _ (((buffers a).heapEntry + BitVec.ofNat 64 off -
          (buffers a).heapEntry).toNat) s
      rw [site_offset (by omega)]
    · intro atEntry
      exact head _ _ rfl (Option.some.inj (pc.symm.trans atEntry)) atEntry
    · intro event xs eq same
      subst es
      exact False.elim (tail event List.mem_cons_self same)
    · intro event mem
      exact tail event (List.mem_of_mem_tail mem)

theorem heap_path (e : Loaded load a) (ok : check a .heap s)
    {rx : Bool} {n : Nat} {m : Bytes} {h : Heap m n} {b : Block}
    (run : Quic.HeapFree.RISCV64.Steps (buffers a).heapEntry
      (Quic.HeapFree.RISCV64.releaseTrace (heapArgs (buffers a) rx) h b) s t) :
    Runs a (Quic.HeapFree.RISCV64.releaseTrace (heapArgs (buffers a) rx) h b) s t :=
  heap_steps e run (fun _ _ _ _ => ok) (Quic.StreamDrop.RISCV64.callee_trace_away _ h b)

end Quic.StreamFree.RISCV64
