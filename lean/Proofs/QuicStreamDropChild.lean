import Expected.QuicStreamDropCall
import Proofs.QuicStreamDropBridge

namespace Quic.StreamDrop.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Load Profile)

variable {profile : Profile} {l : Load profile} {p : Buffers} {links : Links profile}

theorem Resolved.targets (r : Resolved l p links)
    (pc : p.entry = l.actualEntry) (linked : l.linkedEntry = (linkMap profile).entry) :
    links.receiver.actualEntry = p.entry + rxDelta profile ∧
    continuation links.receiver = p.entry + rxReturn profile := by
  rw [pc, links.receiver.entryIdentity, l.entryIdentity, r.entry, r.rxSlide, linked]
  unfold continuation
  rw [links.receiver.callIdentity, r.branch, r.rxSlide]
  cases profile <;> (simp only [linkMap,rxDelta,rxReturn,Profile.callLength]; bv_omega)

/-- The nested invocation is built from the same borrowed state, reindexed
    after the two queue cleanup stores and the write of the offset word. -/
def receiveInput {m original mid : Bytes} {n stream : Nat} {h : Heap original n}
    {k : Heap mid n} {tx rx : List Nat} {q : StreamDropRx.Registered.Buffers}
    (size : q.extent = n)
    (steps : Traversal n stream h tx k)
    (slot : StreamSlot h stream) (incoming : StreamDropRx.Chain h stream rx)
    (sep : (tx ++ rx).Nodup)
    (view : ∀ i < n, RX.stateBytes m q i = clear stream mid i)
    (word : RX.offsetWord m q = stream) : RX.Input m q := by
  subst n
  let live := (steps.receiver (done := receiveDone original stream) ⟨slot,incoming,rfl⟩ sep).slot
  have ready := readyReceiver steps slot incoming sep view
  refine ⟨viewHeap (heapAfterClear k live) view,rx,?_,?_⟩
  · rw [word]; exact ready.slot
  · rw [word]; exact ready.chain

end Quic.StreamDrop.Registered
