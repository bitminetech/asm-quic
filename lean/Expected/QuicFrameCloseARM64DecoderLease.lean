import Expected.QuicFrameCloseARM64Platform

namespace Quic.FrameClose.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.FrameClose.Registered


structure DecoderLease {os : OS} (a : Invocation os) : Prop where
  bytes : readsImage a.initial.mem.read8 a.b.decoder (V3.Linked.text os.profile)
  image : ∀ m : Memory, Immutable os.profile a.b m.read8 a.initial.mem.read8 →
    (∀ v, m.perm v = a.initial.mem.perm v) → V3.ARM64.HasImage a.b.decoder m
  wire : ∀ v, a.b.wire.Contains v → a.initial.mem.canRead v 1 = true

end Quic.FrameClose.ARM64
