import Expected.QuicPeerStreamX86Machine
import Expected.QuicOnMaxStreamDataX86Platform

namespace Quic.OnMaxStreamData.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnMaxStreamData.Registered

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

def children (a : Invocation os) : Children Cpu where
  run _ s t := PeerStream.Registered.First Quic.PeerStream.X86_64.engine os.profile
    a.b.peer (Quic.PeerStream.X86_64.children (template a)) s t
  witness _ s t obs :=
    Equal (PeerStream.Registered.requirements (Quic.PeerStream.X86_64.machine os)) ∧
    ∃ h es, obs = .peer es ∧
      PeerStream.Registered.Checked (Quic.PeerStream.X86_64.machine os) (invoke a s h) t es ∧
      Quic.PeerStream.X86_64.Loaded a.calls.peer (invoke a s h) ∧
      Quic.PeerStream.X86_64.LookupLease (invoke a s h) ∧
      Quic.PeerStream.X86_64.CreateLease (invoke a s h)

end Quic.OnMaxStreamData.X86_64
