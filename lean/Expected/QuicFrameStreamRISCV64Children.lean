import Expected.QuicOnStreamFrameRISCV64Machine
import Expected.QuicFrameStreamRISCV64Platform

noncomputable section
namespace Quic.FrameStream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.FrameStream.Registered


def protectedArgs (a : Invocation) (i : Nat) : Prop :=
  a.footprint i ∨ ∃ v, a.b.inner.input.Contains v ∧ (a.physical v).toNat = i

def invoke (a : Invocation) (s : RAMMachine) (h : Header)
    (x : OnStreamFrame.Registered.Resources (a.b.receiver h) (mappedBytesView a.physical s)) :
    Quic.OnStreamFrame.RISCV64.Invocation :=
  ⟨s,a.calls.receiver,a.calls.inner,a.b.receiver h,a.physical,protectedArgs a,x⟩

/-- The uninstrumented execution relation descends into the receiver and
its callees without requiring the packet to decode or a grant to hold.
Trace and grant evidence is checked separately by each registered machine. -/
def peerSteps (a : Invocation) : PeerStream.Registered.Children RAMMachine where
  run k s t := match k with
    | .lookup => ∃ es, StreamFind.RISCV64.Complete a.b.inner.peer.lookup
        (a.b.inner.peer.lookupRet .linuxRV) s es t
    | .create => ∃ es, StreamNew.Registered.Runs Quic.StreamNew.RISCV64.engine
        .linuxRV (a.b.inner.peer.inner .linuxRV) s es t
  witness _ _ _ _ := False

def limitsRun (a : Invocation) (s t : RAMMachine) : Prop :=
  ∃ es, Quic.RxLimits.RISCV64.Executes es s t ∧
    t.regs.get? .PC = some (a.b.inner.limitsResume .linuxRV) ∧
    ∀ e ∈ es, e.pc ≠ a.b.inner.limitsResume .linuxRV

def segmentFootprint (a : Invocation) (i : Nat) : Prop :=
  protectedArgs a i ∨ ∃ v, (a.b.inner.segment .linuxRV).input.Contains v ∧ (a.physical v).toNat = i

def segmentInvoke (a : Invocation) (s : RAMMachine) (x : SegmentAdd.Input) :
    Quic.SegmentAdd.RISCV64.Invocation :=
  ⟨s,a.calls.inner.segment,⟨a.calls.inner.alloc⟩,a.b.inner.segment .linuxRV,x,a.physical,segmentFootprint a⟩

/-- The machine transition does not require a valid insertion request.
The checked witness separately records the entry state, grants and trace. -/
def segmentRun (a : Invocation) (s t : RAMMachine) : Prop :=
  ∃ x, SegmentAdd.Registered.Returned (Quic.SegmentAdd.RISCV64.machine) (segmentInvoke a s x) t

def receiverSteps (a : Invocation) : OnStreamFrame.Registered.Children RAMMachine where
  run k s t := match k with
    | .limits => limitsRun a s t
    | .segment => segmentRun a s t
    | .peer => PeerStream.Registered.First Quic.PeerStream.RISCV64.engine .linuxRV
        a.b.inner.peer (peerSteps a) s t
  witness _ _ _ _ := False

def children (a : Invocation) : Children RAMMachine where
  run _ s t := OnStreamFrame.Registered.First Quic.OnStreamFrame.RISCV64.engine .linuxRV
    a.b.inner (receiverSteps a) s t
  witness _ s t obs :=
    Equal (OnStreamFrame.Registered.requirements Quic.OnStreamFrame.RISCV64.machine) ∧
    ∃ h x, ∃ (owner : OnStreamFrame.Registered.Owned (invoke a s h x).input), ∃ es,
      obs = .receiver es ∧
      Quic.OnStreamFrame.RISCV64.machine.loaded a.calls.receiver ⟨invoke a s h x,owner⟩ ∧
      OnStreamFrame.Registered.Checked Quic.OnStreamFrame.RISCV64.machine ⟨invoke a s h x,owner⟩ t es

/-- Platform grants only. The actual receiver entry, stack and argument
layout, mapped accesses and caller binding are obligations at the branch. -/
structure Lease (a : Invocation) : Prop where
  code : ∀ s, PlatformFrame a s →
    readsImage (mappedRead a.physical s) a.b.inner.entry (OnStreamFrame.Registered.fetchImage .linuxRV)
  fetch : ∀ s, PlatformFrame a s → ∀ off ∈ OnStreamFrame.Registered.rvSites,
    InitialFetchGranules (mapping a s) s (a.b.inner.entry + BitVec.ofNat 64 off)
      (Quic.OnStreamFrame.RISCV64.halfword off) (Quic.OnStreamFrame.RISCV64.halfword (off + 2))
  nested : ∀ s : RAMMachine, PlatformFrame a s →
    ∀ h x, Quic.OnStreamFrame.RISCV64.Lease (invoke a s h x) ∧
      Quic.OnStreamFrame.RISCV64.SegmentLease (invoke a s h x) ∧
      Quic.OnStreamFrame.RISCV64.LimitLease (invoke a s h x)

end Quic.FrameStream.RISCV64
