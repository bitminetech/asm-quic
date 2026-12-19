import Proofs.QuicTPReadStack
import Proofs.QuicStreamFreeView

namespace Quic.TPRead.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved subvalid)
open Quic.HeapFree.Registered (inside)

def cell (p : Profile) (b : Buffers) (i : Nat) := b.fp p + BitVec.ofNat 64 i

/-- The stack lies below the caller's SP, including the child return slot
    on x86. Every remembered word has a non-wrapping, aligned address. -/
structure Installed (p : Profile) (b : Buffers) (m t : Bytes)
    (slots : List (Nat × Address)) : Prop where
  outside : ∀ v : Address, ¬ (b.scratch p).Contains v → t v.toNat = m v.toNat
  value : ∀ d v, (d,v) ∈ slots → wordAt t (cell p b d) = v
  aligned : ∀ d v, (d,v) ∈ slots →
    inside (b.scratch p) (cell p b d) 8 ∧ (cell p b d).toNat = (b.fp p).toNat + d ∧
    (cell p b d).toNat % 8 = 0

variable {p : Profile} {b : Buffers} {m t u : Bytes} {i : Nat} {w : Address}
    {slots : List (Nat × Address)}

theorem Installed.start (p : Profile) (b : Buffers) (m : Bytes) : Installed p b m m [] :=
  ⟨fun _ _ => rfl,by simp,by simp⟩

theorem Installed.push (h : Installed p b m t slots) (g : Geometry p b)
    (fit : i+8 ≤ frame p) (al : i%8 = 0)
    (fresh : ∀ d ∈ slots.map Prod.fst, i+8 ≤ d ∨ d+8 ≤ i)
    (store : u = written t (cell p b i) w) :
    Installed p b m u ((i,w)::slots) := by
  subst u
  have loc : (cell p b i).toNat = (b.fp p).toNat + i := offset_nat g.frameValid fit (by decide)
  have ok : inside (b.scratch p) (cell p b i) 8 := g.frameWord fit (by decide)
  refine ⟨?_,?_,?_⟩
  · intro v away
    have miss : ¬ ((cell p b i).toNat ≤ v.toNat ∧ v.toNat < (cell p b i).toNat + 8) := by
      intro hit
      apply away
      unfold inside at ok
      unfold Region.Contains
      omega
    simp only [written,Quic.HeapAlloc.Write.apply,miss,if_false,h.outside v away]
  · intro d v mem
    rcases List.mem_cons.mp mem with eq|old
    · cases eq
      exact wordWritten _ _ _
    · have := fresh d (List.mem_map.mpr ⟨(d,v),old,rfl⟩)
      have := (h.aligned _ _ old).2.1
      rw [wordPreserved _ _ _ _ (by omega),h.value _ _ old]
  · intro d v mem
    rcases List.mem_cons.mp mem with eq|old
    · cases eq
      have := g.fp_aligned
      exact ⟨ok,loc,by omega⟩
    · exact h.aligned _ _ old

def limitSlots (base : Nat) (l : Limits) : List (Nat × Address) :=
  [(base+64,BitVec.ofNat 64 l.cidLimit),(base+56,BitVec.ofNat 64 l.delay),
   (base+48,BitVec.ofNat 64 l.exponent),(base+40,BitVec.ofNat 64 l.streams),
   (base+32,BitVec.ofNat 64 l.remoteStream),(base+24,BitVec.ofNat 64 l.localStream),
   (base+16,BitVec.ofNat 64 l.maxData),(base+8,BitVec.ofNat 64 l.udp),
   (base,BitVec.ofNat 64 l.idle)]

theorem Installed.record (h : Installed p b m t slots) (g : Geometry p b)
    {v : Address} (hit : b.record.Contains v) : t v.toNat = m v.toNat :=
  h.outside v (fun w => g.recordApart (r := b.stack p) (by simp) v hit
    (Quic.StreamFree.Registered.submem (Geometry.scratchStack p b) w))

theorem Installed.input (h : Installed p b m t slots) (g : Geometry p b)
    {v : Address} (hit : b.input.Contains v) : t v.toNat = m v.toNat :=
  h.outside v (g.inputProtected hit).2

end Quic.TPRead.Registered
