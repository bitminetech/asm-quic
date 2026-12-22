import Expected.QuicOnAckX86ThroughTidy
import Expected.QuicOnAckX86TimerPublic

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load)
open Quic.HeapAlloc (Bytes)
set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}

variable {m : Bytes}

variable {u : Bytes}

def timerChildren (a : Invocation os) : Children Cpu where
  Log := TimerEvents
  run j s t := j = .timer ∧ timerRaw (a.b.child .timer) (resume a.b .timer) s t
  witness j s t es := j = .timer ∧
    ∃ (l : Load os.profile) (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement a.calls) (m : Bytes),
      TimerEnv a u ∧ View a.b (bytes s.mem) m ∧ TimerResult h e u m es t

abbrev Trace := CleanupTrace TimerEvents

def charge := cleanupCharge (fun es : TimerEvents => es.length)

def TimerAccess (a : Invocation os) : Prop :=
  ∃ u : TimerPlacement a.calls, TimerEnv a u ∧ canonical (a.b.child .timer) = true

end Quic.OnAck.X86_64
