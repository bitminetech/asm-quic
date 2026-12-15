import Proofs.QuicStreamAdvancePlan
import Proofs.QuicStreamAdvanceRISCV64Unique
import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64Exit
import Expected.QuicStreamAdvanceRISCV64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveRISCV64Baseline


noncomputable section
namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

open Quic.RISCV64.WordRAM

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l d : Load .linuxRV} {s : RAMMachine}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
variable {p : Buffers} {t : RAMMachine} {m : Bytes} {i : Nat}

def FullLog (profile : Quic.Put24.Contract.Profile) (pub : Public) (es : List Event) : Prop :=
  ∃ firstPart secondPart, ∃ v : Bytes, ∃ heap : Heap v pub.buffers.extent,
    heap.start = pub.heapStart ∧ heap.top = pub.heapTop ∧
    (∀ b, b ∈ heap.blocks ↔ pub.topology b) ∧ heap.freeList = pub.lists ∧
    DrainLog profile pub.buffers pub.stream pub.intervals pub.ack firstPart ∧
    QueueLog pub.buffers pub.stream heap pub.offsets pub.released secondPart ∧
    es = startTrace pub.buffers ++ (firstPart ++ (secondPart ++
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
  have pre : (startTrace x.buffers).length ≤ 10 := by simp [startTrace]
  have post : (returnTrace x.buffers).length ≤ 5 := by simp [returnTrace]
  simp only [List.length_append]
  omega

end Quic.StreamAdvance.RISCV64
