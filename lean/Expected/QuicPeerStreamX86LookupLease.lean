import Expected.QuicPeerStreamX86Platform

namespace Quic.PeerStream.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.PeerStream.Registered

structure LookupLease {os : OS} (a : Invocation os) : Prop where
  text : ∀ m : Mem, Immutable os.profile a.b m.read a.initial.mem.read →
    StreamFind.X86_64.imageInMemory a.b.lookup m = StreamFind.image os.profile

end Quic.PeerStream.X86_64
