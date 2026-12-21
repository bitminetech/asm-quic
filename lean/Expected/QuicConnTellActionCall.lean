import Expected.QuicConnTellExecution
import Expected.QuicConnTellShared
import Expected.QuicActionImages

namespace Quic.ConnTell.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

def actionSite (p : Profile) (j : Fin 3) : Site p :=
  ⟨[1,8,10][j.val]'j.isLt,by cases p <;> revert j <;> decide⟩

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

end Quic.ConnTell.Registered
