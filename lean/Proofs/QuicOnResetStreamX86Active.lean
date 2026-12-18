import Proofs.QuicOnResetStreamX86Decision
import Proofs.QuicOnResetStreamUpdate


namespace Quic.OnResetStream.X86_64

open X86
open Quic.Baseline Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

structure Active (a : Invocation os) (s : Cpu) (off : Nat) : Prop where
  base : Epilogue a (bytes s.mem) s
  pc : s.rip = (buffers a).entry + BitVec.ofNat 64 off
  state : s.regs.rbx = a.b.state
  output : s.regs.rbp = a.b.output
  inputAddr : s.regs.r12 = a.b.request
  ptr : s.regs.rdi = pointer a.input
  owner : s.regs.rsi = connection a.input

end Quic.OnResetStream.X86_64
