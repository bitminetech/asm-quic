import Expected.QuicHistoryReserveBaseline
import Proofs.QuicHeapAllocRegion
import Proofs.QuicHistoryReserveEdges
import Proofs.QuicHistoryReserveScale
import Proofs.QuicHistoryReserveDestination

namespace Quic.HistoryReserve.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside offset_nat inside_offset offset_in)
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {p : Profile} {d : Data p} {r q : Region} {a : Address} {w : Nat}

open Quic.HeapAlloc (readLE)
variable {base want order : Nat}

def answer (d : Data p) := BitVec.ofNat 64 (response d.a).payload

theorem answerZero (d : Data p) : answer d = 0 ↔ selection d.l.resources = none :=
  (wordEq (i := (response d.a).payload) (j := 0) (responseFits d.l) (by decide)).trans
    (zeroResponse d.l)

theorem answerSlot (p : Profile) : ScratchSlot p (argumentOffset p+8) :=
  ⟨by cases p <;> decide,by cases p <;> decide,fun _ hi => payloadApart hi⟩

theorem answerValid (d : Data p) : d.allocBuffers.payload.toNat + 8 ≤ 2^64 :=
  (answerSlot p).top d

theorem answerSpan (ok : selection d.l.resources = some (want,order,base)) :
    Span d (d.key.g.heap.start+base) 4 := by
  have pick := HeapAlloc.Carve.choose (h := d.l.resources.heap) ok
  obtain ⟨align,bound⟩ := HeapAlloc.offset_free_bounds d.l.resources.heap pick.found
  have start := d.l.resources.heap.startAligned
  change Span d (d.a.heap.start + base) 4
  rw [d.l.resources.region]
  have size := d.valid.size
  dsimp only
  exact ⟨by omega,by omega⟩

theorem headerAddress (ok : selection d.l.resources = some (want,order,base)) :
    d.b.state + answer d + (-16) = Offset d.b.state (d.key.g.heap.start+base) := by
  unfold answer
  rw [responseAddress d.l ok]
  change d.b.state + BitVec.ofNat 64 (d.key.g.heap.start+base+16) + (-16) = _
  simp only [BitVec.ofNat_add,Offset];bv_omega

theorem headerValue (ok : selection d.l.resources = some (want,order,base)) :
    readLE ((response d.a).after d.a.readByte) (d.key.g.heap.start+base) 4 = want := by
  have eq : (response d.a).payload - 16 = d.key.g.heap.start+base := by
    rw [responseAddress d.l ok]
    exact Nat.add_sub_cancel _ 16
  have value := (responseOrder d.l ok).2.1
  rw [eq] at value
  exact value

theorem headerRange (ok : selection d.l.resources = some (want,order,base)) :
    6 ≤ want ∧ want ≤ 40 := (responseOrder d.l ok).2.2

theorem replyWord (ok : selection d.l.resources = some (want,order,base)) :
    answer d = BitVec.ofNat 64 (payload (some (blockFor d.a base want))) :=
  congrArg (BitVec.ofNat 64) (responseAddress d.l ok)

theorem noChange (no : selection d.l.resources = none) :
    (response d.a).after d.a.readByte = d.a.readByte := by rw [emptyResponse d.l no];rfl

end Quic.HistoryReserve.Registered
