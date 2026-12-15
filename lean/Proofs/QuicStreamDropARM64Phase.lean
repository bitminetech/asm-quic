import Proofs.QuicStreamDropARM64Public
import Expected.QuicStreamDropARM64Complete

namespace Quic.StreamDrop.ARM64

open Arm64 Quic.Baseline Quic.StreamDrop.Registered
open Quic.HeapAlloc (readLE Write)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc.Registered (offset_in)


open Quic.Put24.Contract (Load)
open Quic.HeapAlloc (Bytes)
set_option maxHeartbeats 2400000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : State}

variable {d : Links os.profile}

set_option maxHeartbeats 3200000
set_option maxRecDepth 22000

open Quic.HeapAlloc (Heap)

abbrev origin {os : OS} (a : Invocation os) := offsetWord (bytes a.initial.mem) (buffers a)
abbrev arena {os : OS} (a : Invocation os) (t : State) := stateBytes (bytes t.mem) (buffers a)
def finished {os : OS} (a : Invocation os) := receiveDone (arena a a.initial) (origin a)

structure Phase {os : OS} (l : Load os.profile) (a : Invocation os) (first : List Event) (s t : State)
    {mid : Bytes} (k : Heap mid a.extent) : Prop where
  send : Behavior a s first
  valid : releasePrefix l a first s
  shape : ∃ tail, first = prologueTrace (buffers a) ++ tail ∧
    Canonical (buffers a) (origin a) a.input.heap a.input.offsets tail
  path : Traversal a.extent (origin a) a.input.heap a.input.offsets k
  ref : ∃ ws, ReleaseResult (stream := origin a) a.input.heap a.input.offsets ws mid
  clear : straight a (clearTrace (buffers a) (origin a)) s t
  view : ∀ i < a.extent, arena a t i = StreamDrop.clear (origin a) mid i
  ctl : Control a t
  pc : t.pc = pcAt (buffers a) (if finished a then 84 else 104)
  pointer : reg t 9 = (buffers a).state + BitVec.ofNat 64 (origin a)

theorem startPhase (e : Loaded l a) :
    ∃ first s t mid, ∃ k : Heap mid a.extent, Phase l a first s t k := by
  let p := buffers a
  obtain ⟨first,s,send⟩ := witness e
  obtain ⟨tail,ws,mid,eq,result⟩ := send.loop
  obtain ⟨k,path⟩ := result.traversed
  obtain ⟨u,r1,pc1,ctl1,ptr1,v1⟩ := zeroTail e result.control result.pc result.ptrReg
  obtain ⟨v,r2,pc2,ctl2,ptr2,v2⟩ := zeroLost e ctl1 pc1 ptr1
  obtain ⟨t,r3,pc3,ctl3,mem,ptr3⟩ := checkDone e ctl2 pc2 ptr2
  have view : ∀ i < a.extent, stateBytes (bytes v.mem) p i = clear (origin a) mid i := by
    unfold p
    rw [v2,v1]
    exact clear_view result.view _
  have bit : receiveDone (stateBytes (bytes v.mem) p) (origin a) = finished a :=
    (readyReceiver path a.input.stream a.input.pending a.input.exclusive view).flag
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

structure Completed {os : OS} (l : Load os.profile) (a : Invocation os) (es : List Event) (r : State) : Prop where
  path : run l a es r
  calls : allCalls l a es r
  result : Outcome a.input.heap (origin a) a.input.offsets a.input.receive (arena a r)
  status : reg r 0 = 0
  abi : (registered os).abi l a r
  memory : MemoryFrame (fun v => ¬ untouched os.profile (buffers a) v) a.initial.mem r.mem
  scope : ∀ event ∈ es, inScope os.profile (buffers a) event
  trace : FullTrace os (buffers a) (origin a) a.input.heap a.input.offsets a.input.receive (finished a) es
  bound : es.length ≤ 96 + 2424 * (a.input.offsets.length + a.input.receive.length)

theorem stream_fits (a : Invocation os) : origin a + 352 ≤ (buffers a).extent :=
  Nat.le_trans a.input.stream.beforeHeap
    (Nat.le_trans (Nat.le_add_right _ _) a.input.heap.containsHeap.2)

end Quic.StreamDrop.ARM64
