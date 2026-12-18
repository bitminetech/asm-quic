import Proofs.QuicPeerStreamX86Limits

namespace Quic.PeerStream.X86_64

open X86
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

structure Epilogue (a : Invocation os) (m : Bytes) (s : Cpu) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.ms = none
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  sp : s.regs.rsp = frameBase (buffers a)

variable {m : Bytes}

theorem Epilogue.atPC (c : Epilogue a m s) {off : Nat}
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 off) : At a s off :=
  ⟨pc,c.live,c.frame⟩

structure Publish (a : Invocation os) (m : Bytes) (s : Cpu) (code offset : Address) : Prop where
  base : Epilogue a m s
  output : s.regs.r13 = a.b.output
  pc : s.rip = (buffers a).entry + BitVec.ofNat 64 217
  error : s.regs.rax = code
  offsetEq : s.regs.rcx = offset

theorem Control.epilogue (c : Control a m s) : Epilogue a m s :=
  ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp⟩


end Quic.PeerStream.X86_64
