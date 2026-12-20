import Expected.QuicStreamFrameReaderCall
import Proofs.QuicStreamFrameReaderKey

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_in inside_offset)
open Quic.StreamFree.Registered (submem subinside subvalid written)

variable {p : Profile} {b : Buffers} {fit : representable b.q}
    {r : Region} {v : Address} {w : Nat} {t u : Bytes}

theorem Geometry.readerInside (g : Geometry p b)
    (loan : r ∈ StreamRead.dataLoans p (readerKey p b fit)) :
    r = b.slot ∨ r = b.state ∨ inside (b.stack p) r.base r.size := by
  simp only [StreamRead.dataLoans,List.mem_cons,List.not_mem_nil,or_false] at loan
  rcases loan with rfl|rfl|rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr (.inr (g.localInside (off := 80) (n := 16) (by decide) (by decide)))
  · exact .inr (.inr (g.localInside (off := 96) (n := 24) (by decide) (by decide)))
  · exact .inr (.inl rfl)
  · exact .inr (.inr g.childStack)

theorem Geometry.readerRead (g : Geometry p b)
    (loan : r ∈ StreamRead.dataLoans p (readerKey p b fit))
    (hit : StreamRead.Within r v w) : reads p b v w := by
  rcases g.readerInside loan with rfl|rfl|stack
  · exact .inr (.inl hit)
  · exact .inl hit
  · exact .inr (.inr (.inr (.inr (subinside stack hit))))

theorem Geometry.readerByte (g : Geometry p b)
    (loan : r ∈ StreamRead.dataLoans p (readerKey p b fit))
    (hit : r.Contains v) : b.state.Contains v ∨ b.slot.Contains v ∨ (b.stack p).Contains v := by
  rcases g.readerInside loan with rfl|rfl|stack
  · exact .inr (.inl hit)
  · exact .inl hit
  · exact .inr (.inr (submem stack hit))

theorem readerWrite
    (hit : (StreamRead.destinationRegion (readerKey p b fit)).Contains v) : writes p b v 1 := by
  have wire : b.wire.Contains v := hit
  exact .inr (.inl ⟨wire.1,wire.2⟩)

theorem Geometry.readerResume (g : Geometry p b) (n : Nat) (le : n ≤ 4) (pos : 0 < n) :
    inside (b.code p) (b.entry+BitVec.ofNat 64 (readerNext p)) n := by
  have bd : readerNext p+4 ≤ (b.code p).size := by
    change readerNext p+4 ≤ (fetchImage p).length
    cases p <;> decide +kernel
  exact inside_offset g.code (by omega) pos

theorem Geometry.readerPC (g : Geometry p b) :
    (b.entry+BitVec.ofNat 64 (readerNext p)).toNat = b.entry.toNat + readerNext p := by
  have bd : readerNext p+4 ≤ (b.code p).size := by
    change readerNext p+4 ≤ (fetchImage p).length
    cases p <;> decide +kernel
  exact Quic.HeapAlloc.Registered.offset_nat g.code bd (by decide)

theorem LengthPair.below (h : LengthPair p b fit t) (g : Geometry p b)
    {x : Address} (low : v.toNat+8 ≤ (b.fp p).toNat) (write : u = written t v x) :
    LengthPair p b fit u := by
  have same (i : Nat) (hi : i < 2) :
      u (localPtr p b 48 + BitVec.ofNat 64 i).toNat =
      t (localPtr p b 48 + BitVec.ofNat 64 i).toNat := by
    have hit : (lengthArea p b).Contains (localPtr p b 48 + BitVec.ofNat 64 i) :=
      offset_in (lengthValid g) (includes (Nat.le_refl 8)) (by omega)
    have miss : ¬ (v.toNat ≤ (localPtr p b 48 + BitVec.ofNat 64 i).toNat ∧
        (localPtr p b 48 + BitVec.ofNat 64 i).toNat < v.toNat+8) := by
      simp only [Region.Contains,lengthArea,localNat g (d := 48) (n := 8) (by decide) (by decide)] at hit
      omega
    rw [write,written,Quic.HeapAlloc.Write.apply,if_neg miss]
  have lo := same 0 (by decide)
  simp at lo
  erw [LengthPair,lo,same 1 (by decide)]
  exact h

end Quic.StreamFrame.Registered
