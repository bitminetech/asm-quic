import Expected.QuicSegmentAddX86Machine
import Expected.QuicRxLimitsX86_64Baseline
import Expected.QuicPeerStreamX86Machine
import Expected.QuicOnStreamFrameX86Platform

namespace Quic.OnStreamFrame.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnStreamFrame.Registered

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

def segmentOS : OS → Quic.SegmentAdd.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def segmentLoad (os : OS) (l : Load os.profile) : Load (segmentOS os).profile :=
  (show os.profile = (segmentOS os).profile by cases os <;> rfl) ▸ l

def segmentInvoke (a : Invocation os) (s : Cpu) (x : SegmentAdd.Input) :
    Quic.SegmentAdd.X86_64.Invocation (segmentOS os) :=
  ⟨s,segmentLoad os a.calls.segment,⟨segmentLoad os a.calls.alloc⟩,a.b.segment os.profile,x,a.readable,a.writable,a.executable⟩

/-- The machine transition does not require a valid insertion request.
The checked witness separately records the entry state, grants and trace. -/
def segmentRun (a : Invocation os) (s t : Cpu) : Prop :=
  ∃ x, SegmentAdd.Registered.Returned (Quic.SegmentAdd.X86_64.machine (segmentOS os)) (segmentInvoke a s x) t

def segmentWitness (a : Invocation os) (s t : Cpu) (obs : Observation) : Prop :=
  Equal (SegmentAdd.Registered.requirements (Quic.SegmentAdd.X86_64.machine (segmentOS os))) ∧
  ∃ x es, obs = .segment es ∧
    Quic.SegmentAdd.X86_64.Loaded (segmentLoad os a.calls.segment) (segmentInvoke a s x) ∧
    SegmentAdd.Registered.Checked (Quic.SegmentAdd.X86_64.machine (segmentOS os)) (segmentInvoke a s x) t es

def children (a : Invocation os) : Children Cpu where
  run k s t := match k with
    | .limits => limitsRun a s t
    | .segment => segmentRun a s t
    | .peer => PeerStream.Registered.First Quic.PeerStream.X86_64.engine os.profile
        a.b.peer (Quic.PeerStream.X86_64.children (template a)) s t
  witness k s t obs := match k with
    | .limits => limitsWitness a s t obs
    | .segment => segmentWitness a s t obs
    | .peer =>
        Equal (PeerStream.Registered.requirements (Quic.PeerStream.X86_64.machine os)) ∧
        ∃ h es, obs = .peer es ∧
          PeerStream.Registered.Checked (Quic.PeerStream.X86_64.machine os) (invoke a s h) t es ∧
          Quic.PeerStream.X86_64.Loaded a.calls.peer (invoke a s h) ∧
          Quic.PeerStream.X86_64.LookupLease (invoke a s h) ∧
          Quic.PeerStream.X86_64.CreateLease (invoke a s h)

end Quic.OnStreamFrame.X86_64
