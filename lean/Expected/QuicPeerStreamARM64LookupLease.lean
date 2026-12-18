import Expected.QuicPeerStreamARM64Platform

namespace Quic.PeerStream.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.PeerStream.Registered

structure LookupLease {os : OS} (a : Invocation os) : Prop where
  text : ∀ m : Memory, Immutable os.profile a.b m.read8 a.initial.mem.read8 →
    (∀ v, m.perm v = a.initial.mem.perm v) → StreamFind.ARM64.HasImage a.b.lookup m

end Quic.PeerStream.ARM64
