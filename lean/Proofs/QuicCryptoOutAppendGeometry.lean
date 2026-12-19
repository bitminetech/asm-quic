import Proofs.QuicCryptoOutAllocationGeometry
import Proofs.QuicCryptoOutHeap

namespace Quic.CryptoOut.Registered

open Quic.Baseline
open Quic.HeapAlloc (Heap Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.TlsAppend (stateRegion AlignedGeometry)

variable {p : Profile} {b : Buffers} {m : Bytes} {q : Request}
variable {l : Load p} {c : Calls p}

theorem appendLinked (resolved : Resolved l c) :
    c.append.linkedEntry = TlsAppend.alignedEntry p ∧
    c.append.linkedCall ∈ TlsAppend.linkedCalls p := by
  rw [resolved.append.1, resolved.append.2.1]
  exact append_site p

namespace Geometry
variable (g : Geometry p b)
include g

theorem tlsInside {h : Heap m b.extent} (layout : Layout h q) :
    inside b.arena (b.state + BitVec.ofNat 64 q.transcript) (8 + TlsAppend.capacity) :=
  inside_offset g.state
    (d := q.transcript) (by rw [← Nat.add_assoc]; exact (fields layout).2.2) (by decide)

theorem tlsAligned {h : Heap m b.extent} (layout : Layout h q) :
    (b.state + BitVec.ofNat 64 q.transcript).toNat % 8 = 0 := by
  have eq : (b.state + BitVec.ofNat 64 q.transcript).toNat = b.state.toNat + q.transcript :=
    offset_nat g.state (w := 8 + TlsAppend.capacity)
      (by rw [← Nat.add_assoc]; exact (fields layout).2.2) (by decide)
  have := layout.transcriptAligned
  have := g.stateAlign
  omega

theorem appendGeo {h : Heap m b.extent} (layout : Layout h q)
    (source : q.count ≤ b.msgSize) (used : Nat) :
    AlignedGeometry p (b.appendKey p q used) := by
  have tls := g.tlsInside layout
  have desc := inStack g.descriptor.1
  have ret := inStack g.nested
  have member : b.appendCode p ∈ b.images p := by simp [Buffers.images]
  have apart : b.arena.Disjoint (b.stack p) := g.stateApart (by simp)
  refine ⟨⟨_, rfl⟩, g.msgAlign, g.descriptor.2, ?_, ?_, ?_, subvalid g.state tls, ?_, ?_, ?_⟩
  · simp [Buffers.appendKey, TlsAppend.atOffset, TlsAppend.window]
  · exact Nat.add_zero b.msg.toNat ▸ b.msg.isLt
  · exact Nat.zero_add q.count ▸ source
  · intro r mem
    simp only [TlsAppend.alignedLoans, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact g.sourceValid
    · exact subvalid g.stack desc
    · exact subvalid g.stack ret
    · exact g.executable member
  · intro r mem v hv hit
    have state := submem tls hv
    simp only [TlsAppend.alignedLoans, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact g.msg b.arena (by simp [Buffers.regions]) v hit state
    · exact apart v state (submem desc hit)
    · exact apart v state (submem ret hit)
    · exact g.stateApart (r := b.appendCode p) (by simp [member]) v state hit
  · exact (List.pairwise_cons.mp g.images_apart).1 (b.appendCode p)
      (by simp) _ (g.resumeInside .append)

end Geometry
end Quic.CryptoOut.Registered
