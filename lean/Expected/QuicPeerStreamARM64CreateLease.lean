import Expected.QuicStreamNewARM64Complete
import Expected.QuicPeerStreamARM64Platform

namespace Quic.PeerStream.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.PeerStream.Registered

structure CreateText {os : OS} (a : Invocation os) (m : Memory) : Prop where
  create : Quic.StreamNew.ARM64.HasImage a.b.create m
  allocation : Quic.AllocSlot.ARM64.HasImage a.b.alloc m
  connImage : Quic.ConnIndex.ARM64.HasImage a.b.conn m
  indexImage : Quic.StreamIndex.ARM64.HasImage a.b.index m

structure CreateLease {os : OS} (a : Invocation os) : Prop where
  text : ∀ m : Memory, Immutable os.profile a.b m.read8 a.initial.mem.read8 →
    (∀ v, m.perm v = a.initial.mem.perm v) → CreateText a m
  heap : a.input.layout.base.table < a.b.extent

end Quic.PeerStream.ARM64
