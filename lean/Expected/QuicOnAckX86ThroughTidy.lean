import Expected.QuicDropSpaceRecordsX86Baseline
import Expected.QuicOnAckX86TidyFirst
import Expected.QuicTPIntX86_64PrefixTrace
import Expected.QuicTPIntX86_64Width

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {a : Invocation os}

variable {s : Cpu}

def tidyChildren (a : Invocation os) (rest : Children Cpu) : Children Cpu where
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

end Quic.OnAck.X86_64
