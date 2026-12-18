import Proofs.QuicOnResetStreamQueues
import Proofs.QuicStreamDropBridge
import Expected.QuicOnResetStreamKey

namespace Quic.OnResetStream.Registered

open Quic.HeapAlloc Quic.HeapFree
open Quic.StreamDrop (viewHeap viewSlot receive_view)
open Quic.StreamDropRx.Registered (stateBytes offsetWord publicKey)
open Quic.StreamFree.Registered (wordAt)
open Quic.Put24.Contract (Profile)
open Quic.OnStopSending (Same)

variable {b : Buffers} {m child mem actual : Bytes} {p : Profile} {r : Resources b m}

def Released {args : StreamDropRx.Registered.Buffers}
    (input : StreamDropRx.Registered.Input mem args) (last : Bytes) : Prop :=
  (∃ writes final, StreamDropRx.Releases args.extent (offsetWord mem args)
      (stateBytes mem args) input.offsets writes final ∧
      (∀ i < args.extent, last i = final i) ∧
      ∀ w ∈ writes, w.offset + w.width ≤ args.extent) ∧
  ∃ heap : Heap last args.extent,
    heap.start = input.heap.start ∧ heap.top = input.heap.top ∧
    ∀ off, (∃ block, allocatedBlock heap off = some block) ↔
      off ∉ input.offsets ∧ ∃ block, allocatedBlock input.heap off = some block

theorem grant (g : Geometry p b) (o : Owned r) (active : accepted (resolved r) (conn r) r.size)
    {args : StreamDropRx.Registered.Buffers} (eq : args = b.drop p)
    (v : PeerStream.Registered.Agree b.extent (view mem b.state)
      (update (resolved r) (conn r) r.errorCode r.size))
    (word : wordAt mem (b.output+8) = selected r) :
    ∃ input : StreamDropRx.Registered.Input mem args,
      publicKey input = dropKey p o ∧ input.offsets = o.rx ∧
      ∀ {last : Bytes}, Released input last → Outcome r o last := by
  subst args
  have w := outputValue (r := r) g active.1.1 word
  obtain ⟨h,same,slot,chain⟩ := changeQueues o active.1.1
  have agree : ∀ i < b.extent, stateBytes mem (b.drop p) i =
      update (resolved r) (conn r) r.errorCode r.size i := v
  let d := viewHeap h agree
  let input : StreamDropRx.Registered.Input mem (b.drop p) :=
    ⟨d,o.rx,by rw [w]; exact viewSlot agree slot,
      by rw [w]; exact StreamDropRx.viewChain agree slot chain⟩
  refine ⟨input,?_,rfl,?_⟩
  · simp only [publicKey,input,d,dropKey,w,viewHeap,same.start,same.top,same.blocks,same.freeList]
  · intro last out
    obtain ⟨⟨writes,final,path,matchFinal,_⟩,heap,start,top,held⟩ := out
    rw [w] at path
    obtain ⟨result,cert,resultEq⟩ := receive_view agree path
    have eq : Same o.heap d := ⟨same.start,same.top,same.blocks,same.freeList⟩
    refine ⟨⟨result,?_,fun i hi => (matchFinal i hi).trans (resultEq i hi)⟩,
      heap,start.trans eq.start,top.trans eq.top,?_⟩
    · unfold conn at active
      rw [Result,if_pos active]
      exact ⟨writes,cert⟩
    · intro off
      change (∃ block, allocatedBlock heap off = some block) ↔ _
      rw [held]
      change (off ∉ o.rx ∧ ∃ block, allocatedBlock d off = some block) ↔ _
      unfold conn at active
      rw [eq.allocation,retired,if_pos active]

end Quic.OnResetStream.Registered
