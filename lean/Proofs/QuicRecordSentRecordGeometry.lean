import Proofs.QuicRecordSentRequest
import Proofs.QuicRecordSentArithmetic

namespace Quic.RecordSent.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)

variable {p : Profile} {b : Buffers} {m orig : Bytes} {x : Input} {d : Nat}


open Quic.StreamFree.Registered (submem)

theorem View.initial (h : View b m orig) (g : Geometry p b) (a : Agrees b orig x) :
    View b m (placed b orig x.arena) := by
  apply View.placed_view g (fun v h' => h v (.inl h'))
  intro i hi
  have eq := h (b.state + BitVec.ofNat 64 i)
    (.inr (offset_in g.state (a := b.state) (w := b.extent) ⟨Nat.le_refl _,Nat.le_refl _⟩ hi))
  rw [show (b.state + BitVec.ofNat 64 i).toNat = b.state.toNat + i from
    offset_nat g.state (d := i) (w := 1) hi (by decide)] at eq
  exact eq.trans (a.state i hi)

namespace Agrees
variable (a : Agrees b orig x) (g : Geometry p b)
include a g

theorem connField (span : d + 8 ≤ 2520) (al : d % 8 = 0) :
    Field b (b.conn x + BitVec.ofNat 64 d) (x.conn + d) := by
  apply g.field
  · rw [Buffers.conn,BitVec.add_assoc,BitVec.ofNat_add]
  · have := a.valid.separate
    have := a.valid.fits
    rw [a.extent]
    omega
  · have := a.valid.aligned
    omega

theorem header : inside b.arena (b.conn x) 2216 := by
  have := a.valid.separate
  have := a.valid.fits
  exact inside_offset g.state (d := x.conn) (by change x.conn + 2216 ≤ b.extent; rw [a.extent]; omega) (by decide)

theorem connAligned : (b.conn x).toNat % 8 = 0 := by
  simpa using (a.connField g (d := 0) (by decide) (by decide)).aligned

theorem usedWord : Field b (b.conn x + 2216) (x.conn + 2216) :=
  a.connField g (d := 2216) (by decide) (by decide)

theorem ringWords (h : View b m orig) :
    wordAt m (b.conn x + 2192) = (lookupInput x).ringBase ∧
    wordAt m (b.conn x + 2200) = (lookupInput x).capacity ∧
    wordAt m (b.conn x + 2208) = (lookupInput x).head ∧
    wordAt m (b.conn x + 2216) = (lookupInput x).index := by
  have v := h.initial g a
  exact ⟨(a.connField g (d := 2192) (by decide) (by decide)).read g v,
    (a.connField g (d := 2200) (by decide) (by decide)).read g v,
    (a.connField g (d := 2208) (by decide) (by decide)).read g v,
    (a.usedWord g).read g v⟩

end Agrees

namespace Geometry
variable (g : Geometry p b)
include g

theorem resultSlot : inside (b.stack p) (b.locator p) 8 := inStack g.locator.1

theorem resultValid : (Region.mk (b.locator p) 8).Valid := subvalid g.stack g.resultSlot

theorem resultState {v n} (h : inside b.arena v n) :
    (Region.mk (b.locator p) 8).Disjoint ⟨v,n⟩ :=
  fun _ o i => g.stateApart (by simp : b.stack p ∈ _) _ (submem h i) (submem g.resultSlot o)

theorem resultText {r} (h : r ∈ b.images p) :
    (Region.mk (b.locator p) 8).Disjoint r :=
  fun _ o i => g.stackApart h _ (submem g.resultSlot o) i

theorem recordValid : (b.recordCode p).Valid :=
  g.executable (by simp [Buffers.images])

end Geometry
end Quic.RecordSent.Registered
