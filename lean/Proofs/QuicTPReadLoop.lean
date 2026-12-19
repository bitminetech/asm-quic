import Proofs.QuicTPReadInstalled
import Proofs.QuicTPReadMask
import Proofs.QuicTPReadWindow
import Proofs.QuicCopyReference
import Expected.QuicTPReadRegions

namespace Quic.TPRead.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamFree.Registered (wordAt submem)
open Quic.HeapFree.Registered (inside)

/-- The unread suffix is measured against the original exclusive bound. -/
structure Remaining (b : Buffers) (m : Bytes) (cur : Address) (wire : Wire) : Prop where
  start : b.start.toNat ≤ cur.toNat
  stop : cur.toNat + wire.length = b.stop.toNat
  byte : ∀ i (h : i < wire.length), m (cur.toNat+i) = wire[i]

variable {p : Profile} {b : Buffers} {m t : Bytes} {cur : Address} {wire : Wire}

theorem Remaining.initial (g : Geometry p b) (m : Bytes) :
    Remaining b m b.start (incomingWire b m) := by
  refine ⟨Nat.le_refl _,?_,?_⟩
  · simpa [incomingWire,octets,Buffers.input] using Nat.add_sub_of_le g.ordered
  · intro i h
    simp [incomingWire,octets]

theorem Remaining.inside_input (h : Remaining b m cur wire) :
    inside b.input cur wire.length := by
  have := h.stop
  have := h.start
  simp only [inside,Buffers.input]
  omega

theorem Remaining.byte_fit (h : Remaining b m cur wire) {i : Nat} (hi : i < wire.length) :
    cur.toNat + i < 2^64 ∧ (cur + BitVec.ofNat 64 i).toNat = cur.toNat + i := by
  have bound : cur.toNat + i < 2^64 := by have := h.stop; omega
  exact ⟨bound,Quic.Copy.address_toNat cur i bound⟩

theorem Remaining.drop (h : Remaining b m cur wire) (n : Nat) (fit : n ≤ wire.length) :
    Remaining b m (cur + BitVec.ofNat 64 n) (wire.drop n) := by
  have lo := h.start
  have hi := h.stop
  have add : (cur + BitVec.ofNat 64 n).toNat = cur.toNat + n :=
    Quic.Copy.address_toNat cur n (by omega)
  refine ⟨by omega,by rw [List.length_drop];omega,?_⟩
  intro i ok
  rw [add,Nat.add_assoc,List.getElem_drop]
  exact h.byte _ _

theorem Remaining.decode {v : Nat} {xs : Wire} (h : Remaining b m cur wire)
    (ok : advance wire = some (v,xs)) :
    let next := cur + BitVec.ofNat 64 (width wire)
    cur.toNat < next.toNat ∧ next ≠ 0 ∧ Remaining b m next xs := by
  have bound := cursor_safe ok h.stop b.stop.isLt
  have addr : (cur + BitVec.ofNat 64 (width wire)).toNat = cur.toNat + width wire :=
    Quic.Copy.address_toNat cur _ bound.2.1
  have eq : xs = wire.drop (width wire) := by
    rw [advance_eq] at ok
    cases e : (EthLib.Networking.Quic.Varint.decodeList wire).toOption with
    | none => simp [e] at ok
    | some z =>
      obtain ⟨x,ys⟩ := z
      simp [e] at ok
      exact ok.2.symm.trans (decoded_rest e).2.2.symm
  have stop := h.stop
  have len := bound.2.2.1
  dsimp only
  refine ⟨by omega,?_,?_⟩
  · intro zero
    rw [zero] at addr
    simp at addr
    omega
  · rw [eq]
    exact h.drop _ (by omega)

theorem Remaining.end_iff (h : Remaining b m cur wire) : cur = b.stop ↔ wire = [] := by
  have stop := h.stop
  rw [← List.length_eq_zero_iff]
  constructor
  · intro eq
    rw [eq] at stop
    omega
  · intro eq
    apply BitVec.eq_of_toNat_eq
    omega

/-- A decoded parameter covers exactly the input region starting after
    its second varint. Its upper endpoint may equal the input bound. -/
structure Segment (b : Buffers) (m : Bytes) (first last : Address) (v : Wire) : Prop where
  lower : b.start.toNat ≤ first.toNat
  upper : last.toNat ≤ b.stop.toNat
  size : first.toNat + v.length = last.toNat
  byte : ∀ i (h : i < v.length), m (first.toNat+i) = v[i]

theorem Remaining.take (h : Remaining b m cur wire) (n : Nat) (fit : n ≤ wire.length) :
    Segment b m cur (cur + BitVec.ofNat 64 n) (wire.take n) := by
  have hi := h.stop
  have add : (cur + BitVec.ofNat 64 n).toNat = cur.toNat + n := Quic.Copy.address_toNat cur n (by omega)
  refine ⟨h.start,by omega,by rw [List.length_take];omega,?_⟩
  intro i ok
  rw [List.getElem_take]
  exact h.byte _ _

theorem Segment.inside_input {last : Address} (h : Segment b m cur last wire) :
    inside b.input cur wire.length := by
  have := h.lower
  have := h.upper
  have := h.size
  simp only [inside,Buffers.input]
  omega

theorem Remaining.field {id : Nat} {v rest : Wire} (h : Remaining b m cur wire)
    (ok : TPRead.field wire = some (id,v,rest)) :
    ∃ xs body,
      let tagEnd := cur + BitVec.ofNat 64 (width wire)
      let first := tagEnd + BitVec.ofNat 64 (width xs)
      let last := first + BitVec.ofNat 64 v.length
      advance wire = some (id,xs) ∧ advance xs = some (v.length,body) ∧
      Remaining b m tagEnd xs ∧ Remaining b m first body ∧
      Segment b m first last v ∧ Remaining b m last rest ∧
      cur.toNat + 2 ≤ first.toNat ∧ rest.length < wire.length := by
  have le := field_bound ok
  rw [← readField_eq,readField] at ok
  cases a : advance wire with
  | none => simp [a] at ok
  | some z =>
    obtain ⟨key,xs⟩ := z
    cases d : advance xs with
    | none => simp [a,d] at ok
    | some z =>
      obtain ⟨n,body⟩ := z
      by_cases fit : n ≤ body.length
      · simp [a,d,fit,guard] at ok
        obtain ⟨rfl,rfl,rfl⟩ := ok
        obtain ⟨a1,_,h1⟩ := h.decode a
        obtain ⟨a2,_,h2⟩ := h1.decode d
        refine ⟨xs,body,?_⟩
        dsimp only
        rw [List.length_take,Nat.min_eq_left fit]
        exact ⟨rfl,d,h1,h2,h2.take n fit,h2.drop n fit,by omega,by omega⟩
      · simp [a,d,fit,guard] at ok
        contradiction

/-- Stack state at the loop head. The spill list includes the x86
    seen word. ARM and RISC-V carry that word in a register. -/
structure LoopMemory (p : Profile) (b : Buffers) (m t : Bytes) (cur : Address)
    (wire : Wire) (q : Pending) (saved : List (Nat × Address)) : Prop where
  tracked : Tracked q
  words : Installed p b m t (limitSlots (stageOffset p) q.limits ++ saved)
  token : ∀ bs, q.token = some bs → octets t ((b.stage p).toNat + 72) 16 = bs
  unread : Remaining b m cur wire

theorem LoopMemory.start {saved : List (Nat × Address)} (g : Geometry p b)
    (words : Installed p b m t (limitSlots (stageOffset p) {} ++ saved)) :
    LoopMemory p b m t b.start (incomingWire b m) {} saved :=
  ⟨.start,words,by simp,Remaining.initial g _⟩

variable {q : Pending} {slots : List (Nat × Address)}

theorem LoopMemory.record (h : LoopMemory p b m t cur wire q slots)
    (g : Geometry p b) : ∀ i < extent, view t b.connection i = view m b.connection i := by
  intro i hi
  have fit : b.connection.toNat + i < 2^64 := by
    have bound : b.connection.toNat + extent ≤ 2^64 := g.record
    omega
  have pos : (b.connection + BitVec.ofNat 64 i).toNat = b.connection.toNat + i :=
    Quic.Copy.address_toNat _ _ fit
  have hit : b.record.Contains (b.connection + BitVec.ofNat 64 i) := by
    simp only [Buffers.record,Region.Contains,pos];omega
  simpa only [view,pos] using h.words.record g hit

theorem LoopMemory.current (h : LoopMemory p b m t cur wire q slots)
    (g : Geometry p b) : Remaining b t cur wire := by
  refine ⟨h.unread.start,h.unread.stop,?_⟩
  intro i hi
  have hit := offset_in g.input h.unread.inside_input hi
  rw [← (h.unread.byte_fit hi).2,h.words.input g hit,(h.unread.byte_fit hi).2,h.unread.byte i hi]

end Quic.TPRead.Registered
