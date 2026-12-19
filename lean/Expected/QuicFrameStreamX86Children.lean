import Expected.QuicOnStreamFrameX86Machine
import Expected.QuicFrameStreamX86Platform

namespace Quic.FrameStream.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.FrameStream.Registered

variable {os : OS}

def invoke (a : Invocation os) (s : Cpu) (h : Header)
    (x : OnStreamFrame.Registered.Resources (a.b.receiver h) (bytes s.mem)) :
    Quic.OnStreamFrame.X86_64.Invocation os :=
  ⟨s,a.calls.receiver,a.calls.inner,a.b.receiver h,x,a.readable,a.writable,a.executable⟩

/-- The uninstrumented execution relation descends into the receiver and
its callees without requiring the packet to decode or a grant to hold.
Trace and grant evidence is checked separately by each registered machine. -/
def peerSteps (a : Invocation os) : PeerStream.Registered.Children Cpu where
  run k s t := match k with
    | .lookup => ∃ es, StreamFind.X86_64.Complete a.b.inner.peer.lookup
        (a.b.inner.peer.lookupRet os.profile) s es t
    | .create => ∃ es, StreamNew.Registered.Runs Quic.StreamNew.X86_64.engine
        os.profile (a.b.inner.peer.inner os.profile) s es t
  witness _ _ _ _ := False

def limitsRun (a : Invocation os) (s t : Cpu) : Prop :=
  ∃ es, Quic.RxLimits.X86_64.Executes a.b.inner.limitsEntry (a.b.inner.limitsResume os.profile) es s t

def segmentOS : OS → Quic.SegmentAdd.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def segmentLoad (os : OS) (l : Load os.profile) : Load (segmentOS os).profile :=
  (show os.profile = (segmentOS os).profile by cases os <;> rfl) ▸ l

def segmentInvoke (a : Invocation os) (s : Cpu) (x : SegmentAdd.Input) :
    Quic.SegmentAdd.X86_64.Invocation (segmentOS os) :=
  ⟨s,segmentLoad os a.calls.inner.segment,⟨segmentLoad os a.calls.inner.alloc⟩,a.b.inner.segment os.profile,x,a.readable,a.writable,a.executable⟩

/-- The machine transition does not require a valid insertion request.
The checked witness separately records the entry state, grants and trace. -/
def segmentRun (a : Invocation os) (s t : Cpu) : Prop :=
  ∃ x, SegmentAdd.Registered.Returned (Quic.SegmentAdd.X86_64.machine (segmentOS os)) (segmentInvoke a s x) t

def receiverSteps (a : Invocation os) : OnStreamFrame.Registered.Children Cpu where
  run k s t := match k with
    | .limits => limitsRun a s t
    | .segment => segmentRun a s t
    | .peer => PeerStream.Registered.First Quic.PeerStream.X86_64.engine os.profile
        a.b.inner.peer (peerSteps a) s t
  witness _ _ _ _ := False

def children (a : Invocation os) : Children Cpu where
  run _ s t := OnStreamFrame.Registered.First Quic.OnStreamFrame.X86_64.engine os.profile
    a.b.inner (receiverSteps a) s t
  witness _ s t obs :=
    Equal (OnStreamFrame.Registered.requirements (Quic.OnStreamFrame.X86_64.machine os)) ∧
    ∃ h x, ∃ (owner : OnStreamFrame.Registered.Owned (invoke a s h x).input), ∃ es,
      obs = .receiver es ∧
      (Quic.OnStreamFrame.X86_64.machine os).loaded a.calls.receiver ⟨invoke a s h x,owner⟩ ∧
      OnStreamFrame.Registered.Checked (Quic.OnStreamFrame.X86_64.machine os) ⟨invoke a s h x,owner⟩ t es

/-- Platform grants only. The actual receiver entry, stack and argument
layout, mapped accesses and caller binding are obligations at the branch. -/
structure Lease (a : Invocation os) : Prop where
  text : ∀ s : Cpu, Immutable os.profile a.b s.mem.read a.initial.mem.read →
    ∀ h x (m : Mem), OnStreamFrame.Registered.Immutable os.profile (a.b.receiver h) m.read s.mem.read →
    Quic.OnStreamFrame.X86_64.Text (invoke a s h x) m
  nested : ∀ s : Cpu, Immutable os.profile a.b s.mem.read a.initial.mem.read →
    ∀ h x, Quic.OnStreamFrame.X86_64.Lease (invoke a s h x) ∧
      Quic.OnStreamFrame.X86_64.SegmentLease (invoke a s h x) ∧
      Quic.OnStreamFrame.X86_64.LimitLease (invoke a s h x)

end Quic.FrameStream.X86_64
