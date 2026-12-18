import Expected.QuicStreamDropRISCV64Complete
import Expected.QuicPeerStreamRISCV64Machine
import Expected.QuicOnStopSendingRISCV64Platform

noncomputable section
namespace Quic.OnStopSending.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnStopSending.Registered


def invoke (a : Invocation) (s : RAMMachine) (h : PeerStream.Registered.Resources a.b.peer (mappedBytesView a.physical s)) :
    Quic.PeerStream.RISCV64.Invocation :=
  ⟨s,a.calls.peer,a.calls.inner,a.b.peer,a.physical, a.footprint, h⟩

def template (a : Invocation) := invoke a a.initial a.input.peer

/-- Platform and code facts for the nested images. CPU entry, readable and
    writable regions, links, input validity and the return PC are proved
    at the call instruction. -/
structure Lease (a : Invocation) : Prop where
  code : ∀ s, PlatformFrame a s →
    readsImage (mappedRead a.physical s) a.b.peer.entry (PeerStream.Registered.fetchImage .linuxRV)
  fetch : ∀ s, PlatformFrame a s → ∀ off ∈ PeerStream.Registered.rvSites,
    InitialFetchGranules (mapping a s) s (a.b.peer.entry + BitVec.ofNat 64 off)
      (Quic.PeerStream.RISCV64.halfword off) (Quic.PeerStream.RISCV64.halfword (off + 2))
  lookup : ∀ s, PlatformFrame a s → ∀ h, Quic.PeerStream.RISCV64.LookupLease (invoke a s h)
  create : ∀ s, PlatformFrame a s → ∀ h, Quic.PeerStream.RISCV64.CreateLease (invoke a s h)

def dropRun (a : Invocation) (s t : RAMMachine) : Prop :=
  ∃ es, Quic.StreamDrop.RISCV64.FullSteps a.b.dropEntry (a.b.receiver .linuxRV).entry a.b.heapEntry es s t ∧
    t.regs.get? .PC = some (a.b.dropResume .linuxRV)

def dropWitness (a : Invocation) (s t : RAMMachine) (obs : Observation) : Prop :=
  ∃ d : Quic.StreamDrop.RISCV64.Invocation, ∃ es,
    obs = .drop es ∧ d.initial = s ∧ Quic.StreamDrop.RISCV64.buffers d = a.b.drop .linuxRV ∧
    d.caller = a.calls.drop ∧ d.callee = a.calls.release ∧ d.physical = a.physical ∧
    Quic.StreamDrop.RISCV64.Ready d.caller d ∧ Quic.StreamDrop.RISCV64.run d.caller d es (d,t) ∧
    Equal (StreamDrop.Registered.requirements Quic.StreamDrop.RISCV64.registered)

def children (a : Invocation) : Children RAMMachine where
  run k s t := match k with
    | .drop => dropRun a s t
    | .peer => PeerStream.Registered.First Quic.PeerStream.RISCV64.engine .linuxRV
        a.b.peer (Quic.PeerStream.RISCV64.children (template a)) s t
  witness k s t obs := match k with
    | .drop => dropWitness a s t obs
    | .peer =>
        Equal (PeerStream.Registered.requirements Quic.PeerStream.RISCV64.machine) ∧
        ∃ h es, obs = .peer es ∧
          PeerStream.Registered.Checked Quic.PeerStream.RISCV64.machine (invoke a s h) t es ∧
          Quic.PeerStream.RISCV64.Loaded a.calls.peer (invoke a s h) ∧
          Quic.PeerStream.RISCV64.LookupLease (invoke a s h) ∧
          Quic.PeerStream.RISCV64.CreateLease (invoke a s h)

end Quic.OnStopSending.RISCV64
