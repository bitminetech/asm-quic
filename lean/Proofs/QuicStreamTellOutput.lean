import Proofs.QuicStreamTellRestore

namespace Quic.StreamTell.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (written)
open Quic.HeapAlloc (Bytes)

variable {p : Profile} {b : Buffers} {m : Bytes}
    {slots : List (Nat × Address)}

theorem Geometry.outputWrite (_g : Geometry p b) : writes p b b.freed 8 :=
  .inr (.inr (.inl (by simp [HeapFree.Registered.inside,Buffers.output])))

theorem Geometry.outputApart (g : Geometry p b) (w : Address) :
    ∀ v : Address, (b.scratch p).Contains v → written m b.freed w v.toNat = m v.toNat := by
  intro v h
  have apart := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
    g.apart).2).2).1 (b.stack p) (by simp)
  have ne : ¬ b.output.Contains v :=
    fun live => apart _ live (StreamFree.Registered.submem (Geometry.scratchStack p b) h)
  simp only [Region.Contains,Buffers.output] at ne
  simp only [written, HeapAlloc.Write.apply]
  split <;> first | rfl | omega

theorem Saved.publish (h : Saved p b m slots) (g : Geometry p b) (w : Address)
    (fit : ∀ i x, (i,x) ∈ slots → i + 8 ≤ frame p) :
    Saved p b (written m b.freed w) slots :=
  h.keep fit g (g.outputApart w)

end Quic.StreamTell.Registered
