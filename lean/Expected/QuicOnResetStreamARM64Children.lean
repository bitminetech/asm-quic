import Expected.QuicStreamDropRxARM64
import Expected.QuicRxLimitsARM64Baseline
import Expected.QuicPeerStreamARM64Machine
import Expected.QuicOnResetStreamARM64Platform

namespace Quic.OnResetStream.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnResetStream.Registered

variable {os : OS}

def invoke (a : Invocation os) (s : State) (h : PeerStream.Registered.Resources a.b.peer (bytes s.mem)) :
    Quic.PeerStream.ARM64.Invocation os :=
  ⟨s,a.calls.peer,a.calls.inner,a.b.peer,h⟩

def template (a : Invocation os) := invoke a a.initial a.input.peer

/-- Platform and code facts for the nested images. CPU entry, readable and
    writable regions, links, input validity and the return PC are proved
    at the call instruction. -/
structure Lease (a : Invocation os) : Prop where
  text : ∀ m : Memory, PeerStream.Registered.Immutable os.profile a.b.peer
    m.read8 a.initial.mem.read8 →
    (∀ v, m.perm v = a.initial.mem.perm v) → Quic.PeerStream.ARM64.Text (template a) m
  lookup : Quic.PeerStream.ARM64.LookupLease (template a)
  create : Quic.PeerStream.ARM64.CreateLease (template a)

def limitsRun (a : Invocation os) (s t : State) : Prop :=
  ∃ es, Quic.RxLimits.ARM64.Executes a.b.limitsEntry (a.b.limitsResume os.profile) es s t

def limitsWitness (a : Invocation os) (s t : State) (obs : Observation) : Prop :=
  ∃ (o : Quic.RxLimits.ARM64.OS) (l : Load o.profile), ∃ es, obs = .limits es ∧
    HEq l a.calls.limits ∧ Quic.RxLimits.ARM64.Loaded o l s ∧
    Quic.RxLimits.ARM64.Executes l.actualEntry (RxLimits.returnPC l) es s t ∧
    Equal (RxLimits.requirements (Quic.RxLimits.ARM64.registered o))

def dropRun (a : Invocation os) (s t : State) : Prop :=
  ∃ es, Quic.StreamDropRx.ARM64.Steps a.b.dropEntry a.b.heapEntry es s t ∧
    t.pc = a.b.dropResume os.profile

def dropWitness (a : Invocation os) (s t : State) (obs : Observation) : Prop :=
  ∃ (o : Quic.StreamDropRx.ARM64.OS) (d : Quic.StreamDropRx.ARM64.Invocation o), ∃ es,
    obs = .drop es ∧ d.initial = s ∧ Quic.StreamDropRx.ARM64.buffers d = a.b.drop os.profile ∧
    HEq d.caller a.calls.drop ∧ HEq d.callee a.calls.release ∧
    Quic.StreamDropRx.ARM64.Loaded d.caller d ∧ Quic.StreamDropRx.ARM64.run d.caller d es t ∧
    Equal (StreamDropRx.Registered.requirements (Quic.StreamDropRx.ARM64.registered o))

def children (a : Invocation os) : Children State where
  run k s t := match k with
    | .limits => limitsRun a s t
    | .drop => dropRun a s t
    | .peer => PeerStream.Registered.First Quic.PeerStream.ARM64.engine os.profile
        a.b.peer (Quic.PeerStream.ARM64.children (template a)) s t
  witness k s t obs := match k with
    | .limits => limitsWitness a s t obs
    | .drop => dropWitness a s t obs
    | .peer =>
        Equal (PeerStream.Registered.requirements (Quic.PeerStream.ARM64.machine os)) ∧
        ∃ h es, obs = .peer es ∧
          PeerStream.Registered.Checked (Quic.PeerStream.ARM64.machine os) (invoke a s h) t es ∧
          Quic.PeerStream.ARM64.Loaded a.calls.peer (invoke a s h) ∧
          Quic.PeerStream.ARM64.LookupLease (invoke a s h) ∧
          Quic.PeerStream.ARM64.CreateLease (invoke a s h)

end Quic.OnResetStream.ARM64
