import Expected.QuicStreamTellExecution
import Expected.QuicStreamTellShared
import Expected.QuicActionImages

namespace Quic.StreamTell.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

def actionSite (p : Profile) (j : Fin 5) : Site p :=
  ⟨[1,5,10,13,16][j.val]'j.isLt,by cases p <;> revert j <;> decide⟩

abbrev ActionLog := List Action.Registered.InstructionEvent

def withAction {S : Type} (rest : Children S) (run : S → S → Prop)
    (cert : S → S → ActionLog → Prop) : Children S where
  Log := Sum ActionLog rest.Log
  run k s t := match k with
    | .action => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .action,.inl es => cert s t es
    | .action,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.StreamTell.Registered
