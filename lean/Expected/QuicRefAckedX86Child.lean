import Expected.QuicRefAckedX86Entry
import Expected.QuicRefAckedChild
import Expected.QuicStreamAckedX86Entry

namespace Quic.RefAcked.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

variable {os : OS} {l : Load os.profile}

def streamArgs (a : Invocation os) (d : Children l) (s : Cpu) : StreamAcked.Registered.Buffers :=
  ⟨(d.load .stream).actualEntry,s.regs.rdi,s.regs.rsi,s.regs.rsp,s.mem.readSize .q s.regs.rsp,a.extent⟩

def streamInvoke (a : Invocation os) (d : Children l) (s : Cpu)
    (i : StreamAcked.Registered.Input (bytes s.mem) (streamArgs a d s)) :
    StreamAcked.X86_64.Invocation os :=
  ⟨s,d.load .stream,a.extent,a.readable,a.writable,a.executable,i⟩

end Quic.RefAcked.X86_64
