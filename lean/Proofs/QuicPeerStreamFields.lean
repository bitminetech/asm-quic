import Proofs.QuicPeerStreamRequest
import Proofs.QuicPeerStreamLookupSpace
import Proofs.QuicStreamFreeLookup

namespace Quic.PeerStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (subvalid wordAt)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)

variable {p : Profile} {b : Buffers} {mem m : Bytes} {v : Address} {d : Nat}

structure Field (b : Buffers) (mem : Bytes) (v value : Address) : Prop where
  insideState : inside b.arena v 8
  fit : v.toNat + 8 ≤ 2^64
  aligned : v.toNat % 8 = 0
  read : wordAt mem v = value

theorem View.field (h : View b mem m) (g : Geometry p b)
    (eq : v = b.state + BitVec.ofNat 64 d) (fit : d + 8 ≤ b.extent) (align : d % 8 = 0) :
    Field b mem v (BitVec.ofNat 64 (readLE (view m b.state) d 8)) := by
  subst v
  have hit : inside b.arena (b.state + BitVec.ofNat 64 d) 8 :=
    inside_offset g.state fit (by decide)
  have pos : (b.state + BitVec.ofNat 64 d).toNat = b.state.toNat + d :=
    offset_nat g.state fit (by decide)
  refine ⟨hit,subvalid g.state hit,?_,?_⟩
  · rw [pos]; have := g.stateAlign; omega
  · rw [h.same g (.inr hit),wordAt,pos]
    apply congrArg (BitVec.ofNat 64)
    apply Quic.StreamDropRx.readLE_agree
    intro j _
    rw [Nat.add_assoc]; rfl

variable (r : Resources b m)

def lookupSlots (r : Resources b m) :=
  slots r.layout (view m b.state) r.members

abbrev lookupTable (r : Resources b m) := BitVec.ofNat 64 r.layout.base.table

def slotPtr (r : Resources b m) (i : Address) :=
  b.state + StreamAt.result (lookupTable r) i

theorem arenaBounds (g : Geometry p b) :
    StreamFree.Arena r.layout.base b.state b.extent b.extent :=
  ⟨r.input.bounds,g.stateAlign,Nat.le_refl _,g.state⟩

theorem tableLayout (g : Geometry p b) (i : Address) (bound : i.toNat < r.layout.count) :
    ∃ l : StreamAt.Layout (lookupTable r) i, l.stateBase = b.state ∧ l.stateSize = b.extent := by
  have t := (arenaBounds r g).table_word
  exact ⟨⟨b.state,b.extent,r.layout.base.connections,r.layout.count,b.extent,g.stateAlign,
    Nat.lt_of_le_of_lt (Nat.zero_le _) r.input.bounds.ownerBound,r.input.bounds.connBound,
    r.input.bounds.streamBound,bound,t,by rw [show (lookupTable r).toNat = r.layout.base.table from t]; exact r.input.bounds.extent,
    Nat.le_refl _,g.state⟩,rfl,rfl⟩

theorem View.tableField (h : View b mem m) (g : Geometry p b) :
    Field b mem (b.state + 928) (lookupTable r) := by
  have low := r.input.bounds.root_fit
  have high := r.input.bounds.extent
  unfold fixedBytes at low
  have read := h.field g (d := StreamAt.metadataOffset) (v := b.state + 928) rfl
    (by unfold StreamAt.metadataOffset; omega) (by decide)
  rw [r.input.header.streamTable] at read
  exact read

theorem View.headField (h : View b mem m) (g : Geometry p b) :
    Field b mem (streamHead b r.layout) (StreamFind.head (lookupSlots r)) := by
  have low := r.input.bounds.root_fit
  have high := r.input.bounds.extent
  have read := h.field g (d := r.layout.base.root) (v := streamHead b r.layout) rfl (by omega) low.2.2
  rw [frontValue r.input.chain] at read
  exact read

theorem View.slot (h : View b mem m) (g : Geometry p b) (i : Address)
    (bound : i.toNat < r.layout.count) :
    Field b mem (slotPtr r i + 32) ((table r.layout (view m b.state)).id i) ∧
    Field b mem (slotPtr r i + 24) ((table r.layout (view m b.state)).next i) := by
  have pos := r.input.bounds.slot_fit bound
  have eq : slotPtr r i = b.state + BitVec.ofNat 64 (r.layout.base.slot i.toNat) := by
    unfold slotPtr StreamAt.result lookupTable
    rw [(arenaBounds r g).table_word]
    rfl
  rw [eq]
  constructor
  · exact h.field g (d := r.layout.base.slot i.toNat + 32)
      (by rw [BitVec.ofNat_add,BitVec.add_assoc]; rfl) (by omega) (by omega)
  · exact h.field g (d := r.layout.base.slot i.toNat + 24)
      (by rw [BitVec.ofNat_add,BitVec.add_assoc]; rfl) (by omega) (by omega)

theorem logicalValid {q : StreamFind.Table}
    (read : ∀ i : Address, i.toNat < r.layout.count →
      q.id i = (table r.layout (view m b.state)).id i ∧
      q.next i = (table r.layout (view m b.state)).next i) :
    StreamFind.Valid q r.layout.count (lookupSlots r) := by
  have valid := r.input.directory.valid
  refine ⟨?_,valid.acyclic,valid.lengthBound,valid.countBound⟩
  have links := valid.linked
  clear valid
  unfold lookupSlots
  generalize slots r.layout (view m b.state) r.members = xs at links ⊢
  induction links with
  | empty => exact .empty
  | cons bound live id next _ ih =>
    exact .cons bound live ((read _ bound).1.trans id) ((read _ bound).2.trans next) ih

end Quic.PeerStream.Registered
