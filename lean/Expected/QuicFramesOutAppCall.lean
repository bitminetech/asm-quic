import Expected.QuicFramesOutShared
import Expected.QuicFramesOutExecution
import Expected.QuicAppFramesExecution

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

abbrev ApplicationTargets := AppFrames.Registered.Callee → Address

def appSite (p : Profile) : Site p := ⟨11,by cases p <;> decide⟩

def appText (p : Profile) (b : Buffers) : Region :=
  ⟨b.child .application,(AppFrames.Registered.fetchImage p).length⟩

structure AppText (p : Profile) (b : Buffers) (targets : ApplicationTargets) : Prop where
  valid : (appText p b).Valid
  fixed : ∀ v, (appText p b).Contains v → untouched p b v
  state : b.state.Disjoint (appText p b)
  outer : (appText p b).Disjoint (b.code p)
  child : ∀ k, AppFrames.Registered.used p k → ¬ (appText p b).Contains (targets k)
  separate : ∀ k, AppFrames.Registered.used p k → ¬ (b.code p).Contains (targets k)
  distinct : ∀ i j, AppFrames.Registered.used p i → AppFrames.Registered.used p j →
    targets i = targets j → i = j

def withApplication {S α : Type} (rest : Children S) (run : S → S → Prop)
    (cert : S → S → α → Prop) : Children S where
  Log := Sum α rest.Log
  run k s t := match k with
    | .application => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .application,.inl es => cert s t es
    | .application,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

def appCharge {α β : Type} (count : α → Nat) (charge : β → Nat) :
    Sum (List (AppFrames.Registered.Observation α)) β → Nat :=
  Sum.elim (AppFrames.Registered.cost count) charge

end Quic.FramesOut.Registered
