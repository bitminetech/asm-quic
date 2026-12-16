import Expected.QuicRefAckedARM64Entry
import Expected.QuicRefAckedChild
import Expected.QuicStreamAckedARM64Entry

namespace Quic.RefAcked.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

variable {os : OS} {l : Load os.profile}

def streamArgs (a : Invocation os) (d : Children l) (s : State) : StreamAcked.Registered.Buffers :=
  ⟨(d.load .stream).actualEntry,reg s 0,reg s 1,s.sp,reg s 30,a.extent⟩

def streamInvoke (a : Invocation os) (d : Children l) (s : State)
    (i : StreamAcked.Registered.Input (bytes s.mem) (streamArgs a d s)) :
    StreamAcked.ARM64.Invocation os :=
  ⟨s,d.load .stream,a.extent,i⟩

end Quic.RefAcked.ARM64
