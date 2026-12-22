import Expected.QuicOnAckRISCV64AtGrowth

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open CCAckedRFC.RISCV64 (expectedTrace Fetched LoadedEntry)
abbrev GrowthLog := List CCAcked.TraceEvent

def GrowthRun (a : Invocation) (s : RAMMachine) (es : GrowthLog) (t : RAMMachine) :=
  ∃ c : CCAckedRFC.RISCV64.Context, c.body.p = growthCall a s ∧ c.body.map = mapping a s ∧
    c.body.physicalWindow = a.physical (growthPtr a.b) ∧ c.entry = s ∧ c.base = a.b.child .growth ∧
    c.flagPtr = underusedPtr .linuxRV a.b ∧
    LoadedEntry (a.calls (Call.grow.index .linuxRV)) c ∧ es = expectedTrace c ∧
    Fetched (a.b.child .growth) s es t

def growthChildren (a : Invocation) (rest : Children RAMMachine) : Children RAMMachine where
  Log := Sum GrowthLog rest.Log
  run k s t := match k with
    | .growth => growthRaw a.b s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .growth,.inl es => GrowthRun a s es t
    | .growth,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.OnAck.RISCV64
