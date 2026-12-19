import Proofs.QuicTPReadCIDLeases

namespace Quic.TPRead.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid subinside)
open Quic.HeapAlloc.Registered (offset_in inside_offset)
open Quic.Equal (address)

variable {p : Profile} {b : Buffers} {j : Identity} {i : Nat}

theorem Geometry.cidWord (g : Geometry p b) (k : Identity) :
    inside b.record (address b.connection k.offset) 8 :=
  inside_offset g.record (by change k.offset + 8 ≤ extent; cases k <;> decide) (by decide)

theorem Geometry.cidFirst (g : Geometry p b) (hi : i < 20) :
    inside (b.stack p) (address (b.slot p) i) 1 :=
  subinside (Geometry.scratchStack p b) (g.slot_part (i := i) (by omega) (by omega)).1

theorem Geometry.cidSecond (g : Geometry p b) (k : Identity) (hi : i < 20) :
    inside b.record (address (address (address b.connection k.offset) 8) i) 1 := by
  have data := g.cidPayload k (n := 20) (by decide)
  exact subinside data (inside_offset (subvalid g.record data) (d := i) hi (by decide))

theorem Geometry.cidSeparate (g : Geometry p b) {r : Region}
    (ok : r.Valid) (sep : (b.stack p).Disjoint r) {d : Nat} (hi : i < 8) (hd : d < r.size) :
    address (cell p b (resultOffset p)) i ≠ address r.base d := by
  have out := g.frameRead (d := resultOffset p) (w := 8) (by cases p <;> decide) (by decide)
  intro eq
  have left := offset_in g.stack out hi
  rw [show _ + _ = address r.base d from eq] at left
  exact sep _ left (offset_in ok (a := r.base) (w := r.size) (⟨Nat.le_refl _,Nat.le_refl _⟩) hd)

theorem Geometry.cidReturnSeparate (g : Geometry p b) {d : Nat} (hi : i < 8) (hd : d < p.stack) :
    address (cell p b (resultOffset p)) i ≠ address (b.stackBase p) d := by
  have out := g.cidOutput
  have left := offset_in (subvalid g.scratch out)
    (a := cell p b (resultOffset p)) (w := 8) (⟨Nat.le_refl _,Nat.le_refl _⟩) hi
  have stk : inside (b.stack p) (b.stackBase p) p.stack := by simp [inside,Buffers.stack]
  have right := offset_in (subvalid g.stack stk)
    (a := b.stackBase p) (w := p.stack) (⟨Nat.le_refl _,Nat.le_refl _⟩) hd
  intro eq
  rw [show _ + _ = address (b.stackBase p) d from eq] at left
  exact (g.cidApart (n := 0) (by decide)).2.2.1 _ left right

open Quic.CidIs.Registered (Leases Public borrowed inputs calleeCode)

theorem tailLoans {k : Public} (h : Leases p k []) (ok : k.compares) :
    Quic.Equal.Registered.Leases p k.calleeKey [] := by
  have part (r : Region) (mem : r ∈ Quic.Equal.Registered.dataReads p k.calleeKey) :
      r ∈ borrowed p k := by
    simp only [Quic.Equal.Registered.dataReads,Public.calleeKey,List.mem_cons,
      List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> simp [borrowed,inputs,Public.readCount,ok]
  have code : calleeCode p k ∈ borrowed p k := by simp [borrowed]
  refine ⟨fun r hr => h.valid r (part r hr),h.outputValid,h.valid _ code,?_,
    by simp,by simp,h.countAligned,h.outputAligned⟩
  intro r hr
  rcases List.mem_cons.mp hr with rfl|tail
  · exact h.outputSeparate _ code
  · exact h.outputSeparate _ (part _ tail)

end Quic.TPRead.Registered
