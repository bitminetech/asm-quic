import Expected.QuicStreamNewX86Complete
import Expected.QuicPeerStreamX86Platform

namespace Quic.PeerStream.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.PeerStream.Registered

structure CreateText {os : OS} (a : Invocation os) (m : Mem) : Prop where
  create : readsImage m.read a.b.create StreamNew.Registered.x86Image
  allocation : Quic.AllocSlot.X86_64.HasImage a.b.alloc m
  connImage : Quic.ConnIndex.X86_64.memoryImage a.b.conn m =
    Quic.ConnIndex.Registered.image os.profile
  indexImage : Quic.StreamIndex.X86_64.memoryImage a.b.index m =
    Quic.StreamIndex.Registered.image os.profile

structure CreateLease {os : OS} (a : Invocation os) : Prop where
  text : ∀ m : Mem, Immutable os.profile a.b m.read a.initial.mem.read → CreateText a m
  heap : a.input.layout.base.table < a.b.extent

end Quic.PeerStream.X86_64
