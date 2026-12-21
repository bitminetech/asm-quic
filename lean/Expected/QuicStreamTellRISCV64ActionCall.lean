import Expected.QuicStreamTellActionCall
import Expected.QuicStreamTellRISCV64Platform
import Expected.QuicActionRISCV64

noncomputable section
namespace Quic.StreamTell.RISCV64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def appendFootprint (a : Invocation) (req : Quic.Baseline.Address) (i : Nat) : Prop :=
  a.footprint i ∨ ∃ v, i = (a.physical v).toNat ∧
    ((Region.mk req 16).Contains v ∨ (Region.mk a.b.actions 8).Contains v)

def actionInput (a : Invocation) (s : RAMMachine) : Action.RISCV64.Guest where
  machine := s
  physical := a.physical
  readable := a.readable
  executable := a.executable
  footprint := appendFootprint a (Action.RISCV64.reg s .x11)
  extent := a.b.capacity

def throughAction (_a : Invocation) (s t : RAMMachine) (es : ActionLog) : Prop :=
  Action.RISCV64.Executes ((s.regs.get? .x1).getD 0) es s t

structure ActionRun (a : Invocation) (i : Fin 5) (s t : RAMMachine) (es : ActionLog) : Prop where
  entry : Action.RISCV64.Entry (a.calls (actionSite .linuxRV i)) (actionInput a s)
  ran : throughAction a s t es

def actionChildren (a : Invocation) (rest : Children RAMMachine) :=
  withAction rest (fun s t => ∃ es, throughAction a s t es)
    (fun s t es => ∃ i, ActionRun a i s t es)

end Quic.StreamTell.RISCV64
