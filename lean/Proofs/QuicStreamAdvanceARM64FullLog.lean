import Proofs.QuicStreamAdvancePlan
import Proofs.QuicStreamAdvanceARM64Unique
import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64Exit
import Expected.QuicStreamAdvanceARM64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveARM64Baseline


namespace Quic.StreamAdvance.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : State}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
variable {p : Buffers} {t : State} {m : Bytes} {i : Nat}

def FullLog (profile : Quic.Put24.Contract.Profile) (pub : Public) (es : List Event) : Prop :=
  ∃ firstPart secondPart, ∃ v : Bytes, ∃ heap : Heap v pub.buffers.extent,
    heap.start = pub.heapStart ∧ heap.top = pub.heapTop ∧
    (∀ b, b ∈ heap.blocks ↔ pub.topology b) ∧ heap.freeList = pub.lists ∧
    DrainLog profile pub.buffers pub.stream pub.intervals pub.ack firstPart ∧
    QueueLog pub.buffers pub.stream heap pub.offsets pub.released secondPart ∧
    es = prologueTrace pub.buffers ++ (firstPart ++ (secondPart ++
      (finishTrace pub.buffers pub.stream pub.fin pub.next.toNat pub.written ++ returnTrace pub.buffers)))

theorem FullLog.unique {profile : Quic.Put24.Contract.Profile} {x : Public} {es ys : List Event}
    (a : FullLog profile x es) (b : FullLog profile x ys) : es = ys := by
  obtain ⟨u,v,m,h,s,t,bs,l,drain,queue,rfl⟩ := a
  obtain ⟨u',v',m',h',s',t',bs',l',drain',queue',rfl⟩ := b
  have same : Topology h h' :=
    ⟨s.trans s'.symm,t.trans t'.symm,fun b => (bs b).trans (bs' b).symm,l.trans l'.symm⟩
  rw [drain.unique drain',queue.unique queue' same]

theorem FullLog.length {profile : Quic.Put24.Contract.Profile} {x : Public} {es : List Event}
    (a : FullLog profile x es) (lim : x.intervals.length ≤ 6) :
    es.length ≤ 768 + 2448 * x.offsets.length := by
  obtain ⟨u,v,m,h,_,_,_,_,drain,queue,rfl⟩ := a
  have firstPart := drain.bound
  have secondPart := queue.bound
  have ep := finishLength x.buffers x.stream x.fin x.next.toNat x.written
  have pre : (prologueTrace x.buffers).length ≤ 10 := by simp [prologueTrace]
  have post : (returnTrace x.buffers).length ≤ 5 := by simp [returnTrace]
  simp only [List.length_append]
  omega

end Quic.StreamAdvance.ARM64
