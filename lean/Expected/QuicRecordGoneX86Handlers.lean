import Expected.QuicRecordGoneKids
import Expected.QuicRefAckedX86Entry
import Expected.QuicRefLostX86Entry
import Expected.QuicRecordGoneX86Entry

namespace Quic.RecordGone.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

variable {os : OS} {l : Load os.profile}

structure AckContext (a : Invocation os) (d : Children l) (s : Cpu) (b : RefAcked.X86_64.Invocation os) : Prop where
  initial : b.initial = s
  caller : b.caller = d.load .ack
  storage : RefAcked.X86_64.buffers b = ackBuffers (buffers a) d
  readable : b.readable = a.readable
  writable : b.writable = a.writable
  executable : b.executable = a.executable

structure LossContext (a : Invocation os) (d : Children l) (s : Cpu) (b : RefLost.X86_64.Invocation os) : Prop where
  initial : b.initial = s
  caller : b.caller = d.load .loss
  storage : RefLost.X86_64.buffers b = lossBuffers (buffers a) d
  readable : b.readable = a.readable
  writable : b.writable = a.writable
  executable : b.executable = a.executable

end Quic.RecordGone.X86_64