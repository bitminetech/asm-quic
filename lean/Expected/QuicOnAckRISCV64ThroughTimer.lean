import Expected.QuicOnAckRISCV64ThroughTidy
import Expected.QuicOnAckRISCV64TimerPublic

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

variable {m : Bytes}

variable {u : Bytes}

def timerChildren (a : Invocation) : Children RAMMachine where
  Log := TimerEvents
  run j s t := j = .timer ∧ timerRaw (a.b.child .timer) (resume a.b .timer) s t
  witness j s t es := j = .timer ∧
    ∃ (l : Load .linuxRV) (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement a.calls) (m : Bytes),
      TimerEnv a u ∧ View a.b (bytes a s) m ∧ TimerResult h e u m es t

abbrev Trace := CleanupTrace TimerEvents

def charge := cleanupCharge (fun es : TimerEvents => es.length)

def TimerAccess (a : Invocation) : Prop :=
  ∃ u : TimerPlacement a.calls, TimerEnv a u ∧ (a.b.child .timer).toNat % 4 = 0

end Quic.OnAck.RISCV64
