import Expected.QuicPeerStreamARM64Machine
import Expected.QuicOnMaxStreamDataARM64Platform

namespace Quic.OnMaxStreamData.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnMaxStreamData.Registered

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

def children (a : Invocation os) : Children State where
  run _ s t := PeerStream.Registered.First Quic.PeerStream.ARM64.engine os.profile
    a.b.peer (Quic.PeerStream.ARM64.children (template a)) s t
  witness _ s t obs :=
    Equal (PeerStream.Registered.requirements (Quic.PeerStream.ARM64.machine os)) ∧
    ∃ h es, obs = .peer es ∧
      PeerStream.Registered.Checked (Quic.PeerStream.ARM64.machine os) (invoke a s h) t es ∧
      Quic.PeerStream.ARM64.Loaded a.calls.peer (invoke a s h) ∧
      Quic.PeerStream.ARM64.LookupLease (invoke a s h) ∧
      Quic.PeerStream.ARM64.CreateLease (invoke a s h)

end Quic.OnMaxStreamData.ARM64
