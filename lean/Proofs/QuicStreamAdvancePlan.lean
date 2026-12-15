import Proofs.QuicStreamAdvanceSchedule
import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamDropView
import Expected.QuicStreamAdvanceOutcome

namespace Quic.StreamAdvance.Registered
open Quic.HeapAlloc Quic.HeapFree

def Public.next (x : Public) :=
  (StreamAcknowledged.drain x.ack x.intervals).1

def Public.released (x : Public) :=
  retirePrefix x.next.toNat x.base x.offsets x.sizes

variable {p : Buffers} {mem u t : Bytes}

structure Plan (a : Input mem p)
    (h : Heap (drained (offsetWord mem p) (stateBytes mem p)) p.extent)
    (k : Heap u p.extent) : Prop where
  start : h.start = a.heap.start
  top : h.top = a.heap.top
  blocks : h.blocks = a.heap.blocks
  lists : h.freeList = a.heap.freeList
  path : Path p.extent (offsetWord mem p) h a.offsets (retirePrefix (StreamAcknowledged.drain (frontier (offsetWord mem p) (stateBytes mem p)) (pending (offsetWord mem p) (stateBytes mem p))).1.toNat
      (readLE (stateBytes mem p) (baseField (offsetWord mem p)) 8) a.offsets (a.offsets.map (chunkSize (stateBytes mem p)))) k
  ack : frontier (offsetWord mem p) u = (StreamAcknowledged.drain (frontier (offsetWord mem p) (stateBytes mem p)) (pending (offsetWord mem p) (stateBytes mem p))).1
  fin : finSeen (offsetWord mem p) u = finSeen (offsetWord mem p) (stateBytes mem p)
  written : readLE u (writtenField (offsetWord mem p)) 8 = readLE (stateBytes mem p) (writtenField (offsetWord mem p)) 8

set_option maxHeartbeats 800000

theorem prepared {m : Bytes} {n s : Nat} {g : Heap m n} {q : List Nat} (a : Queue g s q)
    (lim : (pending s m).length ≤ 6) :
    ∃ h : Heap (drained s m) n, Queue h s q ∧ h.start = g.start ∧ h.top = g.top ∧
    h.blocks = g.blocks ∧ h.freeList = g.freeList :=
  drain_queue (pending s m) a rfl lim

theorem visible {m : Bytes} {n s : Nat} {g : Heap m n} {q : List Nat} (a : Queue g s q)
    (lim : (pending s m).length ≤ 6) :
    finSeen s (drained s m) = finSeen s m ∧
    readLE (drained s m) (writtenField s) 8 = readLE m (writtenField s) 8 ∧
    readLE (drained s m) (baseField s) 8 = readLE m (baseField s) 8 ∧
    q.map (chunkSize (drained s m)) = q.map (chunkSize m) :=
  consumeVisible (pending s m) a rfl lim

theorem ackResult (a : Input mem p) :
    frontier (offsetWord mem p) (drained (offsetWord mem p) (stateBytes mem p)) = (StreamAcknowledged.drain (frontier (offsetWord mem p) (stateBytes mem p)) (pending (offsetWord mem p) (stateBytes mem p))).1 := by
  rw [← drain_exact (s := offsetWord mem p) (m := stateBytes mem p) a.ackCount]

theorem expectedPrefix (a : Input mem p) :
    let m := stateBytes mem p
    let s := offsetWord mem p
    let t := drained s m
    retirePrefix (frontier s t).toNat (readLE t (baseField s) 8)
      a.offsets (a.offsets.map (chunkSize t)) = (retirePrefix (StreamAcknowledged.drain (frontier (offsetWord mem p) (stateBytes mem p)) (pending (offsetWord mem p) (stateBytes mem p))).1.toNat
      (readLE (stateBytes mem p) (baseField (offsetWord mem p)) 8) a.offsets (a.offsets.map (chunkSize (stateBytes mem p)))) := by
  have vis := visible a.queue (by rw [size_pending];exact a.ackCount)
  have ack : frontier (offsetWord mem p) (drained (offsetWord mem p) (stateBytes mem p)) = (StreamAcknowledged.drain (frontier (offsetWord mem p) (stateBytes mem p)) (pending (offsetWord mem p) (stateBytes mem p))).1 :=
    ackResult a
  dsimp only
  rw [ack,vis.2.2.1,vis.2.2.2]

theorem toPlan (a : Input mem p)
    (h : Heap (drained (offsetWord mem p) (stateBytes mem p)) p.extent)
    (st : h.start = a.heap.start) (top : h.top = a.heap.top)
    (blocks : h.blocks = a.heap.blocks) (lists : h.freeList = a.heap.freeList)
    {released : List Nat} {k : Heap u p.extent}
    (path : Path p.extent (offsetWord mem p) h a.offsets released k) : Plan a h k := by
  have facts := path.public
  have vis := visible a.queue (by rw [size_pending];exact a.ackCount)
  have eq := facts.1.trans (expectedPrefix a)
  exact ⟨st,top,blocks,lists,eq ▸ path,
    facts.2.1.trans (ackResult a),
    facts.2.2.1.trans vis.1,facts.2.2.2.trans vis.2.1⟩

theorem makePlan (a : Input mem p) :
    ∃ h, ∃ u, ∃ k : Heap u p.extent, Plan a h k := by
  obtain ⟨h,q,st,top,blocks,lists⟩ := prepared a.queue (by rw [size_pending];exact a.ackCount)
  obtain ⟨released,u,k,path⟩ := path_total q
  exact ⟨h,u,k,toPlan a h st top blocks lists path⟩

theorem Plan.result {a : Input mem p}
    {h : Heap (drained (offsetWord mem p) (stateBytes mem p)) p.extent} {k : Heap u p.extent}
    (plan : Plan a h k) (view : View p t (finish (offsetWord mem p) u)) :
    Outcome a.heap (offsetWord mem p) a.offsets t := by
  obtain ⟨ref,slot,pr,st,top,owned⟩ := plan.path.result
  let updated := (finish_edit _ _).heap k slot
  refine ⟨(retirePrefix (StreamAcknowledged.drain (frontier (offsetWord mem p) (stateBytes mem p)) (pending (offsetWord mem p) (stateBytes mem p))).1.toNat
      (readLE (stateBytes mem p) (baseField (offsetWord mem p)) 8) a.offsets (a.offsets.map (chunkSize (stateBytes mem p)))),_,pr,⟨u,ref,rfl⟩,view,StreamDrop.viewHeap updated view,
    st.trans plan.start,top.trans plan.top,?_⟩
  intro off
  change (∃ b, allocatedBlock k off = some b) ↔ _
  rw [owned]
  have same : allocatedBlock h off = allocatedBlock a.heap off := by
    unfold allocatedBlock
    rw [plan.start,plan.blocks]
  rw [same]

end Quic.StreamAdvance.Registered
