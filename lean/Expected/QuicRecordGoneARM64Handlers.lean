import Expected.QuicRecordGoneKids
import Expected.QuicRefAckedARM64Entry
import Expected.QuicRefLostARM64Entry
import Expected.QuicRecordGoneARM64Entry

namespace Quic.RecordGone.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

variable {os : OS} {l : Load os.profile}

structure AckContext (a : Invocation os) (d : Children l) (s : State) (b : RefAcked.ARM64.Invocation os) : Prop where
  initial : b.initial = s
  caller : b.caller = d.load .ack
  storage : RefAcked.ARM64.buffers b = ackBuffers (buffers a) d

structure LossContext (a : Invocation os) (d : Children l) (s : State) (b : RefLost.ARM64.Invocation os) : Prop where
  initial : b.initial = s
  caller : b.caller = d.load .loss
  storage : RefLost.ARM64.buffers b = lossBuffers (buffers a) d

end Quic.RecordGone.ARM64