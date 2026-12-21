import Proofs.QuicConnTellVisitWords

namespace Quic.ConnTell.Registered
open Quic.HeapAlloc
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt subvalid submem)
open Quic.StreamTell.Registered (read64At Matches byteRun)
open Quic.StreamDropRx (view_read readLE_bound)

set_option maxHeartbeats 3000000
set_option maxRecDepth 40000

variable {b : Buffers} {p : Profile} {m t : Bytes} {slots : List (Nat × Address)}
    {q : Request} {c : Cursor} {prior : List Nat} {x : Stream} {xs : List Stream}
    {tx : Nat → List Nat} {out : StreamTell.State} {l : Layout}


variable {a z : Nat} {u : Bytes}

theorem VisitFrame.savedWord (fr : VisitFrame p b m t a z) (g : Geometry p b)
    {d : Nat} {w : Address} (bank : Installed p b u m slots)
    (mem : (d,w) ∈ slots) (fresh : VisitSpace p slots) :
    wordAt t (cell p b d) = w := by
  have ok := bank.aligned _ _ mem
  have dis := fresh d (List.mem_map_of_mem mem)
  have pos := ok.2.1
  have flag : (scratchAt p b 40).toNat = (b.fp p).toNat+(sharedOffset p+40) :=
    g.cellNat (visitFit p)
  refine (sameWord (subvalid g.scratch ok.1) (v := cell p b d)
    ⟨Nat.le_refl _,Nat.le_refl _⟩ ?_).trans (bank.value _ _ mem)
  intro v hit
  have area := submem (Geometry.scratchStack p b) (submem ok.1 hit)
  have state : ¬ b.state.Contains v :=
    fun h => (List.pairwise_cons.mp g.apart).1 (b.stack p) (by simp) v h area
  have list : ¬ b.list.Contains v :=
    fun h => (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _ (by simp) v h area
  change ¬ (b.actions.toNat ≤ v.toNat ∧ v.toNat < b.actions.toNat+b.capacity) at list
  have := fr.enough
  simp only [Region.Contains] at hit
  exact fr.keep v state (.inr ⟨by omega,by simp only [Region.Contains];omega⟩) (by omega) (by omega)

theorem VisitFrame.installed (fr : VisitFrame p b m t a z) (g : Geometry p b)
    (bank : Installed p b u m (visitSlots p b u x.index slots)) (fresh : VisitSpace p slots) :
    Installed p b t t slots := by
  have initial := bank.forget (slots := slots) (fun _ h =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
  exact ⟨fun _ _ => rfl,fun _ _ mem => fr.savedWord g initial mem fresh,initial.aligned⟩

theorem VisitFrame.byAddress (fr : VisitFrame p b m t a z) (v : Address)
    (free : ¬ Writable p b v) : t v.toNat = m v.toNat :=
  fr.outside ⟨fun h => free (.inl h),fun h => free (.inr (.inl h)),fun h => free (.inr (.inr h))⟩

end Quic.ConnTell.Registered
