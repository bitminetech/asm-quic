import Expected.QuicPeerStreamRISCV64LookupRun
import Expected.QuicStreamNewRISCV64Complete

namespace Quic.PeerStream.RISCV64

open LeanRV64D Quic.RISCV64.LinuxRAM
open Quic.PeerStream.Registered
open Quic.Baseline (Equal)
open Quic.HeapFree.Registered (Event)

def transition (a : Invocation) (k : Callee) (s t : RAMMachine) : Prop :=
  match k with
  | .lookup => lookupRun a s t
  | .create => ∃ es, StreamNew.Registered.Runs Quic.StreamNew.RISCV64.engine
      .linuxRV (a.b.inner .linuxRV) s es t

def creationWitness (a : Invocation) (s t : RAMMachine) (es : List Event) : Prop :=
  ∃ d : Quic.StreamNew.RISCV64.Invocation,
    d.initial = s ∧ d.calls = a.calls.inner ∧
    Quic.StreamNew.RISCV64.buffers d = a.b.inner .linuxRV ∧
    d.physical = a.physical ∧ d.footprint = a.footprint ∧ Quic.StreamNew.RISCV64.Loaded a.calls.create d ∧
    StreamNew.Registered.Runs Quic.StreamNew.RISCV64.engine .linuxRV (Quic.StreamNew.RISCV64.buffers d) s es t

def coverage : Prop :=
  lookupCoverage ∧
  Equal (StreamNew.Registered.requirements Quic.StreamNew.RISCV64.machine.model)

def children (a : Invocation) : Children RAMMachine where
  run := transition a
  witness k s t e := coverage ∧ match k, e with
    | .lookup, .lookup es => lookupWitness a s t es
    | .create, .create es => creationWitness a s t es
    | _, _ => False

end Quic.PeerStream.RISCV64
