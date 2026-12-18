import Proofs.QuicOnStreamWriteBounds

namespace Quic.OnStreamWrite.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)

set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {p : Profile} {b : Buffers} {m : Bytes} {x : Input}
variable {l : Load p} {c : Calls p}

namespace Geometry

variable (g : Geometry p b)
include g

theorem allocReturn : (b.code p).Contains (b.allocBuffers p).continuation := by
  have := g.resumeInside .alloc
  cases p <;> exact this

theorem allocGeo : HeapAlloc.Registered.Leases (b.allocBuffers p) (allocatorSize p) p.stack := by
  have req := inStack g.request.1
  have out := inStack g.output.1
  have ret := inStack g.nested
  have member : b.allocCode p ∈ b.images p := by simp [Buffers.images]
  have apart : b.arena.Disjoint (b.stack p) := g.stateApart (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact g.state
    · exact subvalid g.stack req
    · exact subvalid g.stack out
    · exact g.executable member
    · exact subvalid g.stack ret
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact g.stateAlign
    · exact g.request.2.2
    · exact g.output.2.2
  · intro r mem v hv hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact apart v hv (submem req hit)
    · exact apart v hv (submem out hit)
    · exact g.stateApart (r := b.allocCode p) (by simp [member]) v hv hit
    · exact apart v hv (submem ret hit)
  · intro r mem v hv hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    have lo : (b.output p).toNat ≤ v.toNat := hv.1
    have := g.output.2.1
    rcases mem with rfl|rfl|rfl
    · have hi : v.toNat < (b.request p).toNat + 8 := hit.2
      have := g.request.2.1
      have inc : requestAt p + 8 = outputAt p := by cases p <;> rfl
      omega
    · exact g.stackApart member v (submem out hv) hit
    · have hi : v.toNat < (b.childSP p).toNat + p.stack := hit.2
      have := g.child_nat
      have := g.fp_nat
      have := g.below
      unfold writable at *
      omega
  · have pairs : (b.code p :: remainder b p).Pairwise Region.Disjoint := g.images_apart
    exact (List.pairwise_cons.mp pairs).1 (b.allocCode p)
      (by simp [remainder]) _ g.allocReturn

theorem allocationLinked (resolved : Resolved l c b) (loc : Located l c b)
    (caller : l.linkedEntry = (linkMap p).entry) {read : Address → BitVec 8}
    (code : readsImage read b.entry (fetchImage p)) :
    HeapAlloc.Registered.Linked c.alloc (b.allocBuffers p) read := by
  let e := allocSite p
  let text := e.bytes ++ e.continuation
  let d := callOffset p .alloc
  have pc : c.alloc.actualCall = b.entry + BitVec.ofNat 64 d := actual_call resolved loc caller .alloc
  have valid : d + text.length ≤ (b.code p).size ∧ 0 < text.length ∧
      ((fetchImage p).drop d).take text.length = text := by
    change d + text.length ≤ (fetchImage p).length ∧ _
    dsimp only [text, d, e]
    cases p <;> decide +kernel
  have fit : inside (b.code p) c.alloc.actualCall text.length := by
    rw [pc]
    exact inside_offset g.code valid.1 valid.2.1
  refine ⟨e, alloc_site p, resolved.alloc.1, resolved.alloc.2.1,
    (return_sites resolved loc caller).2.1, subvalid g.code fit, ?_, ?_, ?_⟩
  · exact fun v hit live => g.stateApart (r := b.code p) (by simp [Buffers.images])
      v hit (submem fit live)
  · exact fun v hit live => g.stackApart (r := b.code p) (by simp [Buffers.images])
      v (submem (inStack g.output.1) hit) (submem fit live)
  · intro i hi
    change i < text.length at hi
    have size : d + text.length ≤ (fetchImage p).length := valid.1
    have hit := congrArg (fun bs : List UInt8 => bs[i]?) valid.2.2
    simp only [List.getElem?_take, if_pos hi, List.getElem?_drop,
      List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (show d + i < (fetchImage p).length by omega),
      Option.some.injEq] at hit
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add, code (d+i) (by omega), hit]

end Geometry
end Quic.OnStreamWrite.Registered
