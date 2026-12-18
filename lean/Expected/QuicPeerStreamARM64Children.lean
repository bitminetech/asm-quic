import Expected.QuicPeerStreamARM64LookupRun
import Expected.QuicStreamNewARM64Complete

namespace Quic.PeerStream.ARM64

open Arm64
open Quic.PeerStream.Registered
open Quic.Baseline (Equal)
open Quic.HeapFree.Registered (Event)

variable {os : OS}

def transition (a : Invocation os) (k : Callee) (s t : State) : Prop :=
  match k with
  | .lookup => lookupRun a s t
  | .create => ∃ es, StreamNew.Registered.Runs Quic.StreamNew.ARM64.engine
      os.profile (a.b.inner os.profile) s es t

def creationWitness (a : Invocation os) (s t : State) (es : List Event) : Prop :=
  ∃ d : Quic.StreamNew.ARM64.Invocation os,
    d.initial = s ∧ d.calls = a.calls.inner ∧
    Quic.StreamNew.ARM64.buffers d = a.b.inner os.profile ∧
    Quic.StreamNew.ARM64.Loaded a.calls.create d ∧
    StreamNew.Registered.Runs Quic.StreamNew.ARM64.engine os.profile (Quic.StreamNew.ARM64.buffers d) s es t

def coverage (os : OS) : Prop :=
  lookupCoverage os ∧
  Equal (StreamNew.Registered.requirements (Quic.StreamNew.ARM64.machine os).model)

def children (a : Invocation os) : Children State where
  run := transition a
  witness k s t e := coverage os ∧ match k, e with
    | .lookup, .lookup es => lookupWitness a s t es
    | .create, .create es => creationWitness a s t es
    | _, _ => False

end Quic.PeerStream.ARM64
