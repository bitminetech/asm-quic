import Expected.QuicPeerStreamX86LookupRun
import Expected.QuicStreamNewX86Complete

namespace Quic.PeerStream.X86_64

open X86
open Quic.PeerStream.Registered
open Quic.Baseline (Equal)
open Quic.HeapFree.Registered (Event)

variable {os : OS}

def transition (a : Invocation os) (k : Callee) (s t : Cpu) : Prop :=
  match k with
  | .lookup => lookupRun a s t
  | .create => ∃ es, StreamNew.Registered.Runs Quic.StreamNew.X86_64.engine
      os.profile (a.b.inner os.profile) s es t

def creationWitness (a : Invocation os) (s t : Cpu) (es : List Event) : Prop :=
  ∃ d : Quic.StreamNew.X86_64.Invocation os,
    d.initial = s ∧ d.calls = a.calls.inner ∧ d.readable = a.readable ∧ d.writable = a.writable ∧ d.executable = a.executable ∧
    Quic.StreamNew.X86_64.buffers d = a.b.inner os.profile ∧
    Quic.StreamNew.X86_64.Loaded a.calls.create d ∧
    StreamNew.Registered.Runs Quic.StreamNew.X86_64.engine os.profile (Quic.StreamNew.X86_64.buffers d) s es t

def coverage (os : OS) : Prop :=
  lookupCoverage os ∧
  Equal (StreamNew.Registered.requirements (Quic.StreamNew.X86_64.machine os).model)

def children (a : Invocation os) : Children Cpu where
  run := transition a
  witness k s t e := coverage os ∧ match k, e with
    | .lookup, .lookup es => lookupWitness a s t es
    | .create, .create es => creationWitness a s t es
    | _, _ => False

end Quic.PeerStream.X86_64
