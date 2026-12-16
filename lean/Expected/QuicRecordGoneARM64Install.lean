import Expected.QuicRecordGoneARM64Handlers

namespace Quic.RecordGone.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

variable {os : OS} {l : Load os.profile}

structure AckImage (a : Invocation os) (d : Children l) : Prop where
  installed : Installed os.profile (buffers a) ((ackBuffers (buffers a) d).code os.profile)
  image : RefAcked.ARM64.HasImage (d.load .ack).actualEntry a.initial.mem

structure LossImage (a : Invocation os) (d : Children l) : Prop where
  installed : Installed os.profile (buffers a) ((lossBuffers (buffers a) d).code os.profile)
  image : RefLost.ARM64.HasImage (d.load .loss).actualEntry a.initial.mem

end Quic.RecordGone.ARM64