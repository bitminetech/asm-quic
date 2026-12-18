import Expected.QuicFrameCloseX86Platform

namespace Quic.FrameClose.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.FrameClose.Registered


structure DecoderLease {os : OS} (a : Invocation os) : Prop where
  bytes : readsImage a.initial.mem.read a.b.decoder (V3.Linked.text os.profile)

end Quic.FrameClose.X86_64
