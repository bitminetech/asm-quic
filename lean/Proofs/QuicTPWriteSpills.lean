import Proofs.QuicTPWriteRecord

namespace Quic.TPWrite.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved subvalid)
open Quic.HeapFree.Registered (inside)

variable {p : Profile} {b : Buffers} {m t u : Bytes} {i : Nat} {w : Address}
    {slots : List (Nat × Address)}

def spill (p : Profile) (b : Buffers) (d : Nat) := b.fp p + BitVec.ofNat 64 d

structure Saved (p : Profile) (b : Buffers) (t : Bytes) (slots : List (Nat × Address)) : Prop where
  value : ∀ d v, (d,v) ∈ slots → wordAt t (spill p b d) = v
  valid : ∀ d v, (d,v) ∈ slots → SpillSlot p b (spill p b d) ∧
    (spill p b d).toNat = (b.fp p).toNat + d

structure Saving (p : Profile) (b : Buffers) (m t : Bytes) (slots : List (Nat × Address))
    : Prop extends Saved p b t slots where
  stable : Stable p b t m
  packet : SamePacket b m t

theorem Saving.start (p : Profile) (b : Buffers) (m : Bytes) : Saving p b m m [] :=
  ⟨⟨by simp,by simp⟩,fun _ _ => rfl,fun _ _ => rfl⟩

theorem Geometry.spillCell (g : Geometry p b) (i : Nat) (fit : i+8 ≤ frame p) (al : i%8 = 0) :
    Cell p b (spill p b i) := by
  have f := g.frameSlot (d := i) (n := 8) (v := spill p b i) rfl fit (by decide) al
  exact ⟨Geometry.inStack f.1,f.1,subvalid g.scratch f.1,f.2.2⟩

theorem Saving.save (h : Saving p b m t slots) (g : Geometry p b)
    (fit : i+8 ≤ frame p) (al : i%8 = 0)
    (away : i+8 ≤ offset p ∨ offset p + 64 ≤ i)
    (fresh : ∀ d ∈ slots.map Prod.fst, i+8 ≤ d ∨ d+8 ≤ i)
    (store : u = written t (spill p b i) w) :
    Saving p b m u ((i,w)::slots) := by
  subst u
  have f := g.frameSlot (d := i) (n := 8) (v := spill p b i) rfl fit (by decide) al
  have pos := f.2.1
  refine ⟨⟨?_,?_⟩,h.stable.compose (Stable.write f.1 _ _),
    h.packet.trans (SamePacket.store g (.inr f.1) _ _)⟩
  · intro d v mem
    rcases List.mem_cons.mp mem with eq|old
    · cases eq
      exact wordWritten _ _ _
    · have := fresh d (List.mem_map.mpr ⟨(d,v),old,rfl⟩)
      have := (h.valid _ _ old).2
      rw [wordPreserved _ _ _ _ (by omega),h.value _ _ old]
  · intro d v mem
    rcases List.mem_cons.mp mem with eq|old
    · cases eq
      have loc := g.fieldNat (i := 0) (by decide) (by decide)
      have base := (g.workFit (i := 0) (n := 8) (by decide) (by decide) (by decide)).2.1
      refine ⟨⟨?_,by omega⟩,pos⟩
      simp only [inside,Buffers.locals]
      omega
    · exact h.valid _ _ old

theorem Saved.keep (h : Saved p b t slots) (k : Keeps p b t u) :
    Saved p b u slots :=
  ⟨fun d v mem => (k _ (h.valid d v mem).1).trans (h.value d v mem),h.valid⟩

structure Started (p : Profile) (b : Buffers) (m t : Bytes) (slots : List (Nat × Address))
    : Prop extends Saving p b m t slots where
  data : Appended p b t t 0 []

theorem Saving.init (h : Saving p b m t slots) (g : Geometry p b)
    (store : u = written t (field p b 16) 17) : Started p b m u slots := by
  subst u
  have c := g.slot (i := 16) (by decide) (by decide)
  refine ⟨⟨h.toSaved.keep ?_,h.stable.compose (Stable.write c.write _ _),
    h.packet.trans (SamePacket.store g (.inr c.write) _ _)⟩,?_⟩
  · intro a ha
    have := ha.2
    have := g.fieldNat (i := 16) (by decide) (by decide)
    exact wordPreserved _ _ _ _ (by omega)
  · exact ⟨packet.empty (by decide) (fun _ _ => rfl),fun _ _ => rfl,
      fun _ _ => rfl,wordWritten _ _ _⟩

end Quic.TPWrite.Registered
