import Expected.QuicOnAckARM64TidyFirst

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {a : Invocation os}

variable {s : Arm64.State}

open Arm64
def tidyChildren (a : Invocation os) (rest : Children Arm64.State) : Children Arm64.State where
  Log := Sum TidyLog rest.Log
  run j s t := match j with
    | .tidy => tidyRaw (a.b.child .tidy) (resume a.b .tidy) s t
    | _ => rest.run j s t
  witness j s t log := match j,log with
    | .tidy,.inl es => tidyReturn (a.b.child .tidy) (resume a.b .tidy) es s t
    | .tidy,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness j s t es

abbrev CleanupTrace (α : Type) := GrowthTrace (Sum TidyLog α)

def cleanupCharge {α : Type} (charge : α → Nat) :=
  growthCharge (Sum.elim (fun es : TidyLog => es.length) charge)

end Quic.OnAck.ARM64
