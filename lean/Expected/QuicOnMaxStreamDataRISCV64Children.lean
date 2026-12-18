import Expected.QuicPeerStreamRISCV64Machine
import Expected.QuicOnMaxStreamDataRISCV64Platform

noncomputable section
namespace Quic.OnMaxStreamData.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnMaxStreamData.Registered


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

def children (a : Invocation) : Children RAMMachine where
  run _ s t := PeerStream.Registered.First Quic.PeerStream.RISCV64.engine .linuxRV
    a.b.peer (Quic.PeerStream.RISCV64.children (template a)) s t
  witness _ s t obs :=
    Equal (PeerStream.Registered.requirements Quic.PeerStream.RISCV64.machine) ∧
    ∃ h es, obs = .peer es ∧
      PeerStream.Registered.Checked Quic.PeerStream.RISCV64.machine (invoke a s h) t es ∧
      Quic.PeerStream.RISCV64.Loaded a.calls.peer (invoke a s h) ∧
      Quic.PeerStream.RISCV64.LookupLease (invoke a s h) ∧
      Quic.PeerStream.RISCV64.CreateLease (invoke a s h)

end Quic.OnMaxStreamData.RISCV64
