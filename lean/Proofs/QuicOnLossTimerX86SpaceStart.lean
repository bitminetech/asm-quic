import Proofs.QuicOnLossTimerX86SpaceChild
import Expected.QuicOnLossTimerX86SpaceEnv
import Proofs.QuicOnLossTimerLookup
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {k : Lookup} {x : Address}

structure SpaceStart (a : Invocation os) (k : Lookup) (x : Address) (s : Cpu) : Prop where
  framed : Framed a s
  valid : Space.Registered.validIndex x
  pc : s.rip = a.b.child .space
  link : s.mem.readSize .q s.regs.rsp = a.b.resume os.profile k.index
  sp : s.regs.rsp = a.b.childSP os.profile
  running : s.ms = none
  clear : s.flags.df = false
  arg : s.regs.rdi = a.b.pnInput os.profile
  out : s.regs.rsi = a.b.pnOutput os.profile
  index : s.mem.readSize .q (a.b.pnInput os.profile) = x

end Quic.OnLossTimer.X86_64
