import Expected.QuicVput2Contract
import Proofs.QuicPut24Contract

namespace Quic.Vput2.Contract

open Quic.Baseline Quic.Put24.Contract

theorem footprint_from_extents (p : Profile) (key : Public)
    (text : (Region.mk key.entry (textSize p)).Valid)
    (input : (Region.mk key.input 8).Valid)
    (output : (Region.mk key.output 8).Valid)
    (stack : p.stack = 8 → (Region.mk key.stack 8).Valid) :
    Quic.Vput2.Contract.Footprint p key := by
  constructor
  · intro e he
    cases p <;>
      simp only [Quic.Vput2.Contract.fetches, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at he <;>
      (rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | he
       all_goals first
       | exact offset_fits _ _ _ _ text (by decide) (by decide)
       | rcases he with rfl | rfl | rfl | rfl <;>
           exact offset_fits _ _ _ _ text (by decide) (by decide))
  · intro e he
    cases p <;>
      simp only [Quic.Vput2.Contract.dataAccesses, Profile.stack, if_true, if_false, Nat.reduceEqDiff,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he <;>
      (rcases he with rfl | rfl | rfl | rfl
       all_goals first
       | exact Or.inl (by simpa using (offset_fits key.input 8 0 8 (kind := .read) input (by decide) (by decide)))
       | simpa using (offset_fits key.output 8 0 1 (kind := .write) output (by decide) (by decide))
       | simpa using (offset_fits key.output 8 1 1 (kind := .write) output (by decide) (by decide))
       | exact Or.inr (by simpa [Profile.stack] using
           (offset_fits key.stack 8 0 8 (kind := .read) (stack rfl) (by decide) (by decide))))

end Quic.Vput2.Contract
