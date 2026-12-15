import Proofs.QuicStreamAdvanceAccess

namespace Quic.StreamAdvance.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes Write readLE)
open Quic.HeapFree.Registered (Event Access inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.RangesAdd (Interval readWord)

variable {p : Buffers} {profile : Profile} {s : Nat} {m t u : Bytes}

def View (p : Buffers) (m t : Bytes) := ∀ i < p.extent, m i = t i

theorem View.trans (a : View p m t) (b : View p t u) : View p m u :=
  fun i hi => (a i hi).trans (b i hi)

theorem View.word (a : View p m t) {i : Nat} (fit : i + 8 ≤ p.extent) :
    readWord m i = readWord t i := by
  apply congrArg (BitVec.ofNat 64)
  exact StreamDropRx.readLE_agree fun j hj => a _ (by omega)

theorem View.write (a : View p m t) (w : Write) : View p (w.apply m) (w.apply t) := by
  intro i hi
  simp only [Write.apply,a i hi]

theorem View.count (a : View p m t) (fit : s + streamBytes ≤ p.extent) :
    RangesRemove.count m (ranges s) = RangesRemove.count t (ranges s) :=
  congrArg UInt8.toNat (a (ranges s) (by unfold streamBytes ranges at *;omega))

theorem View.remove (a : View p m t) (fit : s + streamBytes ≤ p.extent) :
    View p (RangesRemove.byteAfter m (ranges s) 0 6) (RangesRemove.byteAfter t (ranges s) 0 6) := by
  intro i hi
  by_cases scope : ranges s ≤ i ∧ i < ranges s + 104
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le scope.1
    apply removeWithin (i := j) _ (by omega)
    intro k hk
    exact a _ (by unfold streamBytes ranges at *;omega)
  rw [removeOutside _ scope,removeOutside _ scope,a i hi]

def streamAddress (p : Buffers) (s : Nat) := p.state + BitVec.ofNat 64 s

theorem field (p : Buffers) (s off : Nat) :
    streamAddress p s + BitVec.ofNat 64 off = p.state + BitVec.ofNat 64 (s+off) := by
  rw [streamAddress,BitVec.ofNat_add,BitVec.add_assoc]

theorem fieldFit (g : Geometry profile p) (fit : s + streamBytes ≤ p.extent)
    (off width : Nat) (room : off+width ≤ 352) (pos : 0 < width) :
    inside p.stateRegion (streamAddress p s + BitVec.ofNat 64 off) width := by
  rw [field]
  exact inside_offset g.stateValid (d := s+off) (by change s+off+width ≤ p.extent; unfold streamBytes at fit; omega) pos

theorem fields {rs : List Interval} {r : Interval}
    (shape : pending s m = r :: rs) :
    readWord m (s+208) = r.start ∧ readWord m (s+216) = r.stop := by
  have item := at_pending s m 0 (by rw [shape];simp)
  simp only [shape,List.getElem_cons_zero] at item
  rw [show RangesRemove.slotAddress (ranges s) 0 = s+208 by unfold RangesRemove.slotAddress ranges;omega] at item
  rw [item]
  exact ⟨rfl,congrArg (readWord m) (by omega : s+216 = s+208+8)⟩

def localEvent (profile : Profile) (p : Buffers) (e : Event) :=
  (p.code profile).Contains e.pc ∧ eventAllowed profile p e

def DataAllowed (profile : Profile) (p : Buffers) (op : Access × Address × Nat) :=
  match op with
  | (.read, v, w) => inside p.stateRegion v w ∨ inside p.offsetRegion v w ∨
      inside (p.stackRead profile) v w
  | (.write, v, w) => inside p.stateRegion v w ∨ inside (p.stackWrite profile) v w

theorem localBound (g : Geometry profile p) {i w : Nat} {data : List (Access × Address × Nat)}
    (bound : i+w ≤ (p.code profile).size) (pos : 0 < w)
    (ok : ∀ op ∈ data, DataAllowed profile p op) :
    localEvent profile p ⟨p.entry + BitVec.ofNat 64 i,w,data⟩ := by
  have hit := inside_offset g.codeValid bound pos
  have here := offset_in g.codeValid hit (d := 0) pos
  simp only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] at here
  exact ⟨here,Or.inl hit,ok⟩

end Quic.StreamAdvance.Registered
