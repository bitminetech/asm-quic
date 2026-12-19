import Proofs.QuicOnLossTimerARM64SpaceChild
import Expected.QuicOnLossTimerARM64SpaceEnv
import Proofs.QuicOnLossTimerLookup
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {k : Lookup} {x : Address}

structure SpaceStart (a : Invocation os) (k : Lookup) (x : Address) (s : State) : Prop where
  framed : Framed a s
  valid : Space.Registered.validIndex x
  pc : s.pc = a.b.child .space
  link : reg s 30 = a.b.resume os.profile k.index
  sp : s.sp = a.b.fp os.profile
  running : s.status = .Running
  arg : Space.ARM64.inputPtr s = a.b.pnInput os.profile
  out : Space.ARM64.outputPtr s = a.b.pnOutput os.profile
  index : s.mem.read64 (a.b.pnInput os.profile) = x

end Quic.OnLossTimer.ARM64
