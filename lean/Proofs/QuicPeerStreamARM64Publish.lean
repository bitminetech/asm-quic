import Proofs.QuicPeerStreamARM64Limits

namespace Quic.PeerStream.ARM64

open Arm64
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

structure Epilogue (a : Invocation os) (m : Bytes) (s : State) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.status = .Running
  vector : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  reserved : s.regs.read 18 = a.initial.regs.read 18 ∧
    reg s 31 = reg a.initial 31
  sp : s.sp = frameBase (buffers a)

variable {m : Bytes}

theorem Epilogue.atPC (c : Epilogue a m s) {off : Nat}
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 off) : At a s off :=
  ⟨pc,c.live,c.frame⟩

structure Publish (a : Invocation os) (m : Bytes) (s : State) (code offset : Address) : Prop where
  base : Epilogue a m s
  output : reg s 23 = a.b.output
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 232
  error : reg s 0 = code
  offsetEq : reg s 10 = offset

theorem Control.epilogue (c : Control a m s) : Epilogue a m s :=
  ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp⟩


end Quic.PeerStream.ARM64
