import Proofs.QuicOnStreamFrameBridge
import Proofs.QuicOnStreamFrameAfter
import Proofs.QuicSegmentAddDelivery

namespace Quic.OnStreamFrame.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (submem subvalid subinside wordAt wordWritten written)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in)

variable {p : Profile} {b : Buffers} {v : Address} {m n : Bytes}

theorem Geometry.segmentWrites (g : Geometry p b)
    (h : SegmentAdd.Registered.Writable p (b.segment p) v) : Writable p b v :=
  h.imp (fun out => submem g.answerWords.1 out)
    (fun w => w.imp id (fun hit => submem g.innerScratch (submem g.segmentWrite hit)))

def Kept (p : Profile) (b : Buffers) (m n : Bytes) :=
  ∀ v, SegmentAdd.Registered.untouched p (b.segment p) v → n v.toNat = m v.toNat

theorem Kept.after (h : Kept p b m n) (g : Geometry p b) : AfterCall p b m n :=
  fun v hit => h v ⟨fun bad => hit.1 (submem g.answerWords.1 bad),
    hit.2.1,fun bad => hit.2.2 (submem g.segmentWrite bad)⟩

theorem Kept.slot (h : Kept p b m n) (g : Geometry p b) :
    wordAt n (b.output+8) = wordAt m (b.output+8) := by
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro i hi
  have hit := g.answerWords.2.1
  have pos : (b.output+8+BitVec.ofNat 64 i).toNat = (b.output+8).toNat + i :=
    offset_nat (r := ⟨b.output+8,8⟩) (subvalid g.answer hit) (w := 1) hi (by decide)
  rw [← pos]
  have cell := offset_in g.answer hit hi
  apply h
  refine ⟨?_,fun st => g.stateApart List.mem_cons_self _ st cell,
    fun st => g.answerApart List.mem_cons_self _ cell
      (submem (Geometry.scratchStack p b) (submem g.innerScratch (submem g.segmentWrite st)))⟩
  have eq := g.answerWords.2.2.1
  intro bad
  have bound : (b.output+8+BitVec.ofNat 64 i).toNat < b.output.toNat+8 := bad.2
  omega

theorem publishError (q : SegmentAdd.Request) (data : Bytes) (xs : List SegmentAdd.Gap) (mem : Bytes) :
    (SegmentAdd.publish q data xs mem).error < 2^64 := by
  induction xs generalizing mem with
  | nil => exact Nat.zero_lt_succ _
  | cons x xs ih =>
    rw [SegmentAdd.publish]
    split
    · exact (by decide : 1 < 2^64)
    · exact ih _

theorem segmentError (p : Profile) (x : SegmentAdd.Input)
    (h : ∀ j < 8, SegmentAdd.Registered.view n b.output j =
      (EthLib.Base.ByteOrder.toLE 8 x.output.error).getD j 0) :
    wordAt n b.output = BitVec.ofNat 64 x.output.error := by
  have size : x.output.error < 2^64 := publishError _ _ _ _
  have eq := SegmentAdd.Registered.resultBytes (b.segment p) n size
  apply Eq.trans _ (wordWritten n b.output (BitVec.ofNat 64 x.output.error))
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  exact fun i hi => (h i hi).trans (eq i hi).symm

end Quic.OnStreamFrame.Registered
