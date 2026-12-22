import Expected.QuicOnAckARM64AtGrowth

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {a : Invocation os}

variable {s : Arm64.State}

open CCAckedRFC.ARM64 (expectedTrace LoadedEntry)
open CCAcked.ARM64 (Fetched)
abbrev GrowthLog := List CCAcked.TraceEvent

def GrowthRun (a : Invocation os) (s : Arm64.State) (es : GrowthLog) (t : Arm64.State) :=
  LoadedEntry (growthOS os) (growthLoad (a.calls (Call.grow.index os.profile))) s ∧
    es = expectedTrace (a.b.child .growth) s ∧
    Fetched (CCAckedRFC.ARM64.program (a.b.child .growth)) s es t

def growthChildren (a : Invocation os) (rest : Children Arm64.State) : Children Arm64.State where
  Log := Sum GrowthLog rest.Log
  run k s t := match k with
    | .growth => growthRaw a.b s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .growth,.inl es => GrowthRun a s es t
    | .growth,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.OnAck.ARM64
