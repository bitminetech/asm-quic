import Expected.QuicStreamFrameContract
import Expected.QuicStreamReadContract

namespace Quic.StreamFrame.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

def bodyStart : Profile → Nat
  | .linuxRV => 112
  | _ => 0

def localPtr (p : Profile) (b : Buffers) (off : Nat) : Address :=
  b.fp p + BitVec.ofNat 64 (bodyStart p + off)

def childSP (p : Profile) (b : Buffers) := b.fp p - BitVec.ofNat 64 p.stack

def readerSite (p : Profile) : Site p := ⟨4,by cases p <;> decide⟩

def readerNext : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 308
  | .linuxRV => 234
  | _ => 333

def readerCode (p : Profile) (b : Buffers) : Region :=
  ⟨b.child .payload,StreamRead.fetchLength p⟩

def readerKey (p : Profile) (b : Buffers) (h : representable b.q) : StreamRead.Public :=
  ⟨b.child .payload,b.entry + BitVec.ofNat 64 (readerNext p),childSP p b,
    b.stream,b.arena,localPtr p b 80,localPtr p b 96,b.output,
    readRequest b.q h (plan b.q h),b.q.queue⟩

end Quic.StreamFrame.Registered
