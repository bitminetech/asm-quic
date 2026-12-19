import Expected.QuicOnStreamFrameARM64Machine
import Expected.QuicFrameStreamARM64Platform

namespace Quic.FrameStream.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.FrameStream.Registered

variable {os : OS}

def invoke (a : Invocation os) (s : State) (h : Header)
    (x : OnStreamFrame.Registered.Resources (a.b.receiver h) (bytes s.mem)) :
    Quic.OnStreamFrame.ARM64.Invocation os :=
  ⟨s,a.calls.receiver,a.calls.inner,a.b.receiver h,x⟩

/-- The uninstrumented execution relation descends into the receiver and
its callees without requiring the packet to decode or a grant to hold.
Trace and grant evidence is checked separately by each registered machine. -/
def peerSteps (a : Invocation os) : PeerStream.Registered.Children State where
  run k s t := match k with
    | .lookup => ∃ es, StreamFind.ARM64.Complete a.b.inner.peer.lookup
        (a.b.inner.peer.lookupRet os.profile) s es t
    | .create => ∃ es, StreamNew.Registered.Runs Quic.StreamNew.ARM64.engine
        os.profile (a.b.inner.peer.inner os.profile) s es t
  witness _ _ _ _ := False

def limitsRun (a : Invocation os) (s t : State) : Prop :=
  ∃ es, Quic.RxLimits.ARM64.Executes a.b.inner.limitsEntry (a.b.inner.limitsResume os.profile) es s t

def segmentOS : OS → Quic.SegmentAdd.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def segmentLoad (os : OS) (l : Load os.profile) : Load (segmentOS os).profile :=
  (show os.profile = (segmentOS os).profile by cases os <;> rfl) ▸ l

def segmentInvoke (a : Invocation os) (s : State) (x : SegmentAdd.Input) :
    Quic.SegmentAdd.ARM64.Invocation (segmentOS os) :=
  ⟨s,segmentLoad os a.calls.inner.segment,⟨segmentLoad os a.calls.inner.alloc⟩,a.b.inner.segment os.profile,x⟩

/-- The machine transition does not require a valid insertion request.
The checked witness separately records the entry state, grants and trace. -/
def segmentRun (a : Invocation os) (s t : State) : Prop :=
  ∃ x, SegmentAdd.Registered.Returned (Quic.SegmentAdd.ARM64.machine (segmentOS os)) (segmentInvoke a s x) t

def receiverSteps (a : Invocation os) : OnStreamFrame.Registered.Children State where
  run k s t := match k with
    | .limits => limitsRun a s t
    | .segment => segmentRun a s t
    | .peer => PeerStream.Registered.First Quic.PeerStream.ARM64.engine os.profile
        a.b.inner.peer (peerSteps a) s t
  witness _ _ _ _ := False

def children (a : Invocation os) : Children State where
  run _ s t := OnStreamFrame.Registered.First Quic.OnStreamFrame.ARM64.engine os.profile
    a.b.inner (receiverSteps a) s t
  witness _ s t obs :=
    Equal (OnStreamFrame.Registered.requirements (Quic.OnStreamFrame.ARM64.machine os)) ∧
    ∃ h x, ∃ (owner : OnStreamFrame.Registered.Owned (invoke a s h x).input), ∃ es,
      obs = .receiver es ∧
      (Quic.OnStreamFrame.ARM64.machine os).loaded a.calls.receiver ⟨invoke a s h x,owner⟩ ∧
      OnStreamFrame.Registered.Checked (Quic.OnStreamFrame.ARM64.machine os) ⟨invoke a s h x,owner⟩ t es

/-- Platform grants only. The actual receiver entry, stack and argument
layout, mapped accesses and caller binding are obligations at the branch. -/
structure Lease (a : Invocation os) : Prop where
  text : ∀ s : State, Immutable os.profile a.b s.mem.read8 a.initial.mem.read8 → (∀ v, s.mem.perm v = a.initial.mem.perm v) →
    ∀ h x (m : Memory), OnStreamFrame.Registered.Immutable os.profile (a.b.receiver h) m.read8 s.mem.read8 →
    (∀ v, m.perm v = s.mem.perm v) → Quic.OnStreamFrame.ARM64.Text (invoke a s h x) m
  nested : ∀ s : State, Immutable os.profile a.b s.mem.read8 a.initial.mem.read8 → (∀ v, s.mem.perm v = a.initial.mem.perm v) →
    ∀ h x, Quic.OnStreamFrame.ARM64.Lease (invoke a s h x) ∧
      Quic.OnStreamFrame.ARM64.SegmentLease (invoke a s h x) ∧
      Quic.OnStreamFrame.ARM64.LimitLease (invoke a s h x)

end Quic.FrameStream.ARM64
