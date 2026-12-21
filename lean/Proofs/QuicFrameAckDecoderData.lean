import Proofs.QuicFrameAckDecoderRegions

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt wordWritten wordPreserved written subvalid submem subinside)
open Quic.Put24.Contract (Load)
open Quic.StreamLost.Linked (Incoming)
open Quic.Lookup (atByte Holds Loan)
open Quic.TPRead.Registered (readsImage)

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p}

def decoderLoan (p : Profile) (b : Buffers) : Loan :=
  ⟨Readable p b,Writable p b,Readable p b,
    fun x => Executable p b x ∨ (tripleCode p b).Contains x,[]⟩

namespace TripleSite
variable (j : TripleSite)

def data (loc : Located l calls b) (r : Resolved l calls)
    (link : l.linkedEntry = (linkMap p).entry) (g : Geometry p b) (z : TripleCode p b)
    {i : Nat} (ordered : i ≤ b.stop) : V3.Data p where
  a := j.args p b i
  l := calls (j.call.index p)
  e := j.edge p
  loan := decoderLoan p b
  site := List.getElem_mem _
  origin := by rw [(r _).1]; cases j <;> cases p <;> rfl
  call := by rw [(r _).2.1]; cases j <;> cases p <;> decide +kernel
  pc := j.entry loc
  resume := (j.call.afterCall link loc r).symm
  ordered := ordered
  cap := g.bounded
  aligned := ⟨g.aligned _ (by simp [args]),(j.boundsRead g i).2,
    (j.resultValid g i).2,g.nested_aligned⟩
  packet := g.input
  bounds := j.boundsValid g i
  output := (j.resultValid g i).1
  stack := by
    change (childSP p b).toNat+p.stack < _
    rw [g.childEnd]
    exact BitVec.isLt _
  disjoint := fun _ mem _ h => (j.inputs (i := i) g mem h).2
  text := by
    intro s hs
    have good : s.Valid ∧ ∀ v, s.Contains v → (decoderLoan p b).executable v := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl
      · exact ⟨z.valid,fun _ h => .inr h⟩
      · exact ⟨subvalid g.code (j.sourceInside g i),fun _ h => .inl (submem (j.sourceInside g i) h)⟩
    refine ⟨good.1,?_,good.2⟩
    intro v hit out
    have safe : untouched p b v := (good.2 v hit).elim g.codeProtected (z.fixed v)
    exact safe.notWritable (j.resultAccess g out).1
  ret := z.apart _ (j.returnInside g i)
  reads := fun _ mem _ h =>
    ⟨(j.inputs (i := i) g mem h).1,(j.inputs (i := i) g mem h).1⟩
  writes := fun _ h => j.resultAccess (i := i) g h
  concurrent := by intro pair h; cases h

variable {v : Address} {n i : Nat}

theorem store (g : Geometry p b) (h : V3.CanWrite (j.args p b i) v n) :
    n = 8 ∧ writes p b v 8 ∧ v.toNat % 8 = 0 ∧ inside (j.args p b i).result v 8 := by
  obtain ⟨rfl,k,hk,rfl⟩ := h
  have bound : 8*k+8 ≤ (j.args p b i).result.size := by change 8*k+8 ≤ 32;omega
  obtain ⟨valid,al⟩ := j.resultValid g i
  have slot := inside_offset valid bound (by decide)
  refine ⟨rfl,?_,?_,slot⟩
  · cases j
    · exact .inr (.inl (subinside (g.workHit (d := 64) (n := 32) (by decide) (by decide)) slot))
    · exact .inr (.inr (.inr (subinside (g.sharedHit (d := 16) (n := 32) (by decide) (by decide)) slot)))
  · change ((j.args p b i).result.base + BitVec.ofNat 64 (8*k)).toNat % 8 = 0
    rw [offset_nat valid bound (by decide)]
    change ((j.args p b i).output.toNat + 8*k)%8 = 0
    omega

theorem load (g : Geometry p b) (h : V3.CanRead p (j.args p b i) v n) :
    (n = 1 ∨ n = 8) ∧ v.toNat % n = 0 ∧ reads p b v n := by
  have hdr := j.boundsRead g i
  have tail : reads p b ((j.args p b i).bounds+8) 8 := by
    have slot := inside_offset (j.boundsValid g i) (d := 8) (w := 8)
      (by change 8+8 ≤ 16;decide) (by decide)
    rcases hdr.1 with h|h|h|h|h
    · exact .inl (subinside h slot)
    · exact .inr (.inl (subinside h slot))
    · exact .inr (.inr (.inl (subinside h slot)))
    · exact .inr (.inr (.inr (.inl (subinside h slot))))
    · exact .inr (.inr (.inr (.inr (subinside h slot))))
  rcases h with ⟨rfl,h|h|⟨k,h⟩⟩|⟨rfl,x,_,hi,h⟩
  · subst v
    refine ⟨.inr rfl,hdr.2,?_⟩
    cases j
    · exact g.requestRead (d := 24) (by decide) (by decide)
    · exact .inr (.inr (.inr (.inr (g.frameRead (Geometry.sharedFit p (d := 0)
        (by decide)) (by decide)))))
  · subst v
    refine ⟨.inr rfl,?_,tail⟩
    have pos := offset_nat (j.boundsValid g i) (d := 8) (w := 8)
      (by change 8+8 ≤ 16;decide) (by decide)
    change ((j.args p b i).bounds+8).toNat = (j.args p b i).bounds.toNat+8 at pos
    rw [pos]
    have := hdr.2
    omega
  · subst v
    refine ⟨.inr rfl,?_,.inr (.inr (.inr (.inr ?_)))⟩
    · have := g.nested_aligned.trans k
      change (b.fp p - BitVec.ofNat 64 p.stack).toNat%8 = 0
      omega
    · have := subinside (Geometry.scratchStack p b) g.linkSlot
      rw [k] at this
      exact this
  · subst v
    exact ⟨.inl rfl,Nat.mod_one _,.inr (.inr (.inl (inside_offset g.input (d := x) hi (by decide))))⟩

end TripleSite
end Quic.FrameAck.Registered
