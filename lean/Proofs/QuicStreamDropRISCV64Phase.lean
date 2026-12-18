import Proofs.QuicStreamDropRISCV64Public
import Expected.QuicStreamDropRISCV64Complete

noncomputable section
namespace Quic.StreamDrop.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamDrop.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {l : Load .linuxRV} {a : Invocation} {p : Buffers} {s t : RAMMachine} {m : Bytes}




variable {d : Links .linuxRV}

set_option maxHeartbeats 3200000
set_option maxRecDepth 22000

open Quic.HeapAlloc (Heap)

abbrev origin (a : Invocation) := streamOf a
abbrev arena (a : Invocation) (t : RAMMachine) := stateBytes (bytes a t) (buffers a)
def finished (a : Invocation) := receiveDone (arena a a.initial) (origin a)

structure Phase (l : Load .linuxRV) (a : Invocation) (first : List Event) (s t : RAMMachine)
    {mid : Bytes} (k : Heap mid a.extent) : Prop where
  send : Behavior a s first
  valid : releasePrefix l a first s
  shape : ∃ tail, first = startTrace (buffers a) ++ tail ∧
    Canonical (buffers a) (origin a) a.input.heap a.input.offsets tail
  path : Traversal a.extent (origin a) a.input.heap a.input.offsets k
  ref : ∃ ws, ReleaseResult (stream := origin a) a.input.heap a.input.offsets ws mid
  clear : straight a (clearTrace (buffers a) (origin a)) s t
  view : ∀ i < a.extent, arena a t i = StreamDrop.clear (origin a) mid i
  ctl : Control a t
  pc : At (a := a) l t (if finished a then 68 else 82)
  pointer : HasWord t 5 (ptr (buffers a) (origin a))

theorem startPhase (e : Loaded l a) :
    ∃ first s t mid, ∃ k : Heap mid a.extent, Phase l a first s t k := by
  let p := buffers a
  obtain ⟨first,s,send⟩ := witness e
  obtain ⟨tail,ws,mid,_,eq,result⟩ := send.loop
  obtain ⟨k,path⟩ := result.traversed
  have loopPC : At (a := a) l s 48 := ⟨by rw [← buffer_entry e]; exact result.pc,result.frame⟩
  obtain ⟨u,r1,pc1,ctl1,ptr1,v1⟩ := zeroTail e result.control loopPC result.ptrReg
  obtain ⟨v,r2,pc2,ctl2,ptr2,v2⟩ := zeroLost e ctl1 pc1 ptr1
  obtain ⟨t,r3,pc3,ctl3,mem,ptr3⟩ := checkDone e ctl2 pc2 ptr2
  have view : ∀ i < a.extent, stateBytes (bytes a v) p i = clear (origin a) mid i := by
    unfold p
    rw [v2,v1]
    exact clear_view result.view _
  have bit : receiveDone (stateBytes (bytes a v) p) (origin a) = finished a :=
    (readyReceiver path a.input.stream a.input.pending a.input.exclusive view).flag
  rw [← buffer_entry e] at r1 r2 r3
  refine ⟨first,s,t,mid,k,send,?_,⟨tail,eq,result.trace⟩,path,⟨ws,result.reference⟩,
    ⟨combine (combine r1 r2) r3,clearTrace_away e.geometry _⟩,?_,ctl3,?_,ptr3⟩
  · intro pre post r split prefixRun _ entry
    have checked := send.checked
    rw [split] at checked
    rw [← buffer_entry e] at prefixRun
    exact (checked.cut e.geometry prefixRun) entry
  · unfold arena
    rw [mem]
    exact view
  · rw [← bit]
    exact pc3

structure Completed (l : Load .linuxRV) (a : Invocation) (es : List Event) (r : RAMMachine) : Prop where
  path : run l a es (a,r)
  calls : allCalls l a es r
  result : Outcome a.input.heap (origin a) a.input.offsets a.input.receive (arena a r)
  status : reg r .x10 = 0
  exactStatus : r.regs.get? .x10 = some 0
  abi : registered.abi l a (a,r)
  memory : MemoryFrame (fun v => ¬ untouched .linuxRV (buffers a) v) (bytes a a.initial) (bytes a r)
  scope : ∀ event ∈ es, inScope .linuxRV (buffers a) event
  trace : FullTrace (buffers a) (origin a) a.input.heap a.input.offsets a.input.receive (finished a) es
  bound : es.length ≤ 96 + 2424 * (a.input.offsets.length + a.input.receive.length)

theorem stream_fits (a : Invocation) : origin a + 352 ≤ (buffers a).extent :=
  Nat.le_trans a.input.stream.beforeHeap
    (Nat.le_trans (Nat.le_add_right _ _) a.input.heap.containsHeap.2)

end Quic.StreamDrop.RISCV64
