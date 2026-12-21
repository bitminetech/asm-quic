import Expected.QuicStreamTellShared
import Proofs.QuicStreamTellCalls
import Proofs.QuicStreamTellReadWord

namespace Quic.StreamTell.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamFree.Registered (wordAt written subvalid subinside wordPreserved)

variable {p : Profile} {b : Buffers} {m t u : Bytes} {slots : List (Nat × Address)}
    {v w : Address}

/-- Child stores below the caller's frame preserve every saved word,
    including local inputs that remain live across the call. -/
theorem Installed.below (bank : Installed p b m t slots)
    (hit : inside (b.scratch p) v 8) (low : v.toNat + 8 ≤ (b.fp p).toNat)
    (eq : u = written t v w) : Installed p b m u slots := by
  subst u
  refine ⟨?_,?_,bank.aligned⟩
  · intro x outside
    have no : ¬ (v.toNat ≤ x.toNat ∧ x.toNat < v.toNat+8) := by
      intro h
      apply outside
      unfold Region.Contains
      unfold inside at hit
      omega
    simp only [written,Quic.HeapAlloc.Write.apply,no,if_false,bank.outside x outside]
  · intro d value mem
    have := (bank.aligned d value mem).2.1
    rw [wordPreserved _ _ _ _ (by omega),bank.value _ _ mem]

end Quic.StreamTell.Registered
