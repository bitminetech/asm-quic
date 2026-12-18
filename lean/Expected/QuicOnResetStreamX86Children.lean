import Expected.QuicStreamDropRxX86
import Expected.QuicRxLimitsX86_64Baseline
import Expected.QuicPeerStreamX86Machine
import Expected.QuicOnResetStreamX86Platform

namespace Quic.OnResetStream.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnResetStream.Registered

variable {os : OS}

def invoke (a : Invocation os) (s : Cpu) (h : PeerStream.Registered.Resources a.b.peer (bytes s.mem)) :
    Quic.PeerStream.X86_64.Invocation os :=
  ⟨s,a.calls.peer,a.calls.inner,a.b.peer,h, a.readable, a.writable, a.executable⟩

def template (a : Invocation os) := invoke a a.initial a.input.peer

/-- Platform and code facts for the nested images. CPU entry, readable and
    writable regions, links, input validity and the return PC are proved
    at the call instruction. -/
structure Lease (a : Invocation os) : Prop where
  text : ∀ m : Mem, PeerStream.Registered.Immutable os.profile a.b.peer
    m.read a.initial.mem.read →
    Quic.PeerStream.X86_64.Text (template a) m
  lookup : Quic.PeerStream.X86_64.LookupLease (template a)
  create : Quic.PeerStream.X86_64.CreateLease (template a)

def limitsRun (a : Invocation os) (s t : Cpu) : Prop :=
  ∃ es, Quic.RxLimits.X86_64.Executes a.b.limitsEntry (a.b.limitsResume os.profile) es s t

def limitsWitness (a : Invocation os) (s t : Cpu) (obs : Observation) : Prop :=
  ∃ (o : Quic.RxLimits.X86_64.OS) (l : Load o.profile), ∃ es, obs = .limits es ∧
    HEq l a.calls.limits ∧ Quic.RxLimits.X86_64.Loaded o l s ∧
    Quic.RxLimits.X86_64.Executes l.actualEntry (RxLimits.returnPC l) es s t ∧
    Equal (RxLimits.requirements (Quic.RxLimits.X86_64.registered o))

def dropRun (a : Invocation os) (s t : Cpu) : Prop :=
  ∃ es, Quic.StreamDropRx.X86_64.Steps a.b.dropEntry a.b.heapEntry es s t ∧
    t.rip = a.b.dropResume os.profile

def dropWitness (a : Invocation os) (s t : Cpu) (obs : Observation) : Prop :=
  ∃ (o : Quic.StreamDropRx.X86_64.OS) (d : Quic.StreamDropRx.X86_64.Invocation o), ∃ es,
    obs = .drop es ∧ d.initial = s ∧ Quic.StreamDropRx.X86_64.buffers d = a.b.drop os.profile ∧
    HEq d.caller a.calls.drop ∧ HEq d.callee a.calls.release ∧
    Quic.StreamDropRx.X86_64.Loaded d.caller d ∧ Quic.StreamDropRx.X86_64.run d.caller d es t ∧
    Equal (StreamDropRx.Registered.requirements (Quic.StreamDropRx.X86_64.registered o))

def children (a : Invocation os) : Children Cpu where
  run k s t := match k with
    | .limits => limitsRun a s t
    | .drop => dropRun a s t
    | .peer => PeerStream.Registered.First Quic.PeerStream.X86_64.engine os.profile
        a.b.peer (Quic.PeerStream.X86_64.children (template a)) s t
  witness k s t obs := match k with
    | .limits => limitsWitness a s t obs
    | .drop => dropWitness a s t obs
    | .peer =>
        Equal (PeerStream.Registered.requirements (Quic.PeerStream.X86_64.machine os)) ∧
        ∃ h es, obs = .peer es ∧
          PeerStream.Registered.Checked (Quic.PeerStream.X86_64.machine os) (invoke a s h) t es ∧
          Quic.PeerStream.X86_64.Loaded a.calls.peer (invoke a s h) ∧
          Quic.PeerStream.X86_64.LookupLease (invoke a s h) ∧
          Quic.PeerStream.X86_64.CreateLease (invoke a s h)

end Quic.OnResetStream.X86_64
