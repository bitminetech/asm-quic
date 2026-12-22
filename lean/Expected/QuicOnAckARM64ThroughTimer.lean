import Expected.QuicOnAckARM64ThroughTidy
import Expected.QuicOnAckARM64TimerPublic

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load)
open Quic.HeapAlloc (Bytes)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Arm64
variable {s : Arm64.State}

variable {m : Bytes}

variable {u : Bytes}

def timerChildren (a : Invocation os) : Children Arm64.State where
  Log := TimerEvents
  run j s t := j = .timer ∧ timerRaw (a.b.child .timer) (resume a.b .timer) s t
  witness j s t es := j = .timer ∧
    ∃ (l : Load os.profile) (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement a.calls) (m : Bytes),
      TimerEnv a u ∧ View a.b (bytes s.mem) m ∧ TimerResult h e u m es t

abbrev Trace := CleanupTrace TimerEvents

def charge := cleanupCharge (fun es : TimerEvents => es.length)

def TimerAccess (a : Invocation os) : Prop :=
  ∃ u : TimerPlacement a.calls, TimerEnv a u

end Quic.OnAck.ARM64
