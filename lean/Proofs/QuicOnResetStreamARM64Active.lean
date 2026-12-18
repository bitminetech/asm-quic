import Proofs.QuicOnResetStreamARM64Decision
import Proofs.QuicOnResetStreamUpdate


namespace Quic.OnResetStream.ARM64

open Arm64
open Quic.Baseline Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

structure Active (a : Invocation os) (s : State) (off : Nat) : Prop where
  base : Epilogue a (bytes s.mem) s
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 off
  state : reg s 19 = a.b.state
  output : reg s 20 = a.b.output
  inputAddr : reg s 21 = a.b.request
  ptr : reg s 22 = pointer a.input
  owner : reg s 23 = connection a.input

theorem Assessed.active {off : Nat} (k : Assessed a s off) : Active a s off :=
  ⟨k.base,k.pc,k.state,k.output,k.inputAddr,k.ptr,k.owner⟩

end Quic.OnResetStream.ARM64
