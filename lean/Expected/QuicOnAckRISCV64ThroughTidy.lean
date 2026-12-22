import Expected.QuicOnAckRISCV64TidyFirst
import Expected.QuicRingTidyRV

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
def tidyChildren (a : Invocation) (rest : Children RAMMachine) : Children RAMMachine where
  Log := Sum TidyLog rest.Log
  run j s t := match j with
    | .tidy => tidyRaw a s t
    | _ => rest.run j s t
  witness j s t log := match j,log with
    | .tidy,.inl es => tidyReturn a (resume a.b .tidy) es s t
    | .tidy,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness j s t es

abbrev CleanupTrace (α : Type) := GrowthTrace (Sum TidyLog α)

def cleanupCharge {α : Type} (charge : α → Nat) :=
  growthCharge (Sum.elim (fun es : TidyLog => es.length) charge)

end Quic.OnAck.RISCV64
