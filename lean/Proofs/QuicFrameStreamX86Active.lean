import Proofs.QuicFrameStreamX86Record

namespace Quic.FrameStream.X86_64

open X86
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


structure Active (a : Invocation os) (xs : List Address) (k : Address) (s : Cpu) : Prop where
  base : Epilogue a (original a) s
  words : Records os.profile a.b (bytes s.mem) xs
  state : s.regs.rbx = a.b.state
  packet : s.regs.rbp = a.b.packet
  output : s.regs.r12 = a.b.output
  kind : s.regs.r13 = BitVec.ofNat 64 a.input.q.kind
  stop : s.regs.rsi = BitVec.ofNat 64 a.input.q.stop
  src : s.regs.rdi = a.b.packet
  ptr : s.regs.rdx = (buffers a).args os.profile + BitVec.ofNat 64 (8*xs.length)
  mask : s.regs.r11 = k

structure Reading (a : Invocation os) (xs : List Address) (k : Address) (i : Nat) (s : Cpu) : Prop where
  fixed : Active a xs k s
  cursor : s.regs.r10 = BitVec.ofNat 64 i

structure Produced (a : Invocation os) (xs : List Address) (k : Address) (i : Nat)
    (v : Address) (s : Cpu) : Prop where
  reading : Reading a xs k i s
  result : s.regs.r9 = v

structure Accumulating (a : Invocation os) (xs : List Address) (k : Address) (i endAt : Nat)
    (v : Address) (s : Cpu) : Prop where
  partialValue : Produced a xs k i v s
  bound : s.regs.r8 = BitVec.ofNat 64 endAt

variable {xs : List Address} {k v : Address} {i : Nat}

end Quic.FrameStream.X86_64
