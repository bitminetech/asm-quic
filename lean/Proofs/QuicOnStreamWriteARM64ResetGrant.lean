import Proofs.QuicOnStreamWriteARM64EnterReset
import Proofs.QuicOnStreamWriteResetInput
import Proofs.QuicStreamResetLocalGeometry
import Proofs.QuicStreamDropChild

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.StreamFree.Registered (subinside)

abbrev ResetInput (a : Invocation os) (s : State) :=
  StreamResetLocal.Registered.Input (bytes s.mem) (a.b.resetBuffers os.profile)

def resetCall (a : Invocation os) (s : State) (i : ResetInput a s) : Quic.StreamResetLocal.ARM64.Invocation os :=
  ⟨s,a.calls.reset,a.calls.drop,a.calls.release,a.b.resetBuffers os.profile,
    i⟩

theorem reset_writes (e : Loaded load a) :
    Within ((a.b.resetBuffers os.profile).stackWrite) (a.b.scratch os.profile) := by
  have h : Within ((a.b.resetBuffers os.profile).stackWrite) ((a.b.resetBuffers os.profile).stackRead os.profile) :=
    ⟨Nat.le_refl _,Nat.add_le_add_left (Nat.le_add_right _ _) _⟩
  exact subinside e.geometry.resetFrames.reset h

theorem drop_writes (e : Loaded load a) :
    Within (((a.b.resetBuffers os.profile).drop os.profile).stackWrite os.profile) (a.b.scratch os.profile) := by
  have h : Within (((a.b.resetBuffers os.profile).drop os.profile).stackWrite os.profile) (((a.b.resetBuffers os.profile).drop os.profile).stackRead os.profile) :=
    ⟨Nat.le_refl _,Nat.add_le_add_left (Nat.le_add_right _ _) _⟩
  exact subinside e.geometry.resetFrames.drop h

theorem receive_writes (e : Loaded load a) :
    Within (((a.b.resetBuffers os.profile).receiver os.profile).stackWrite os.profile) (a.b.scratch os.profile) := by
  have h : Within (((a.b.resetBuffers os.profile).receiver os.profile).stackWrite os.profile) (((a.b.resetBuffers os.profile).receiver os.profile).stackRead os.profile) :=
    ⟨Nat.le_refl _,Nat.add_le_add_left (Nat.le_add_right _ _) _⟩
  exact subinside e.geometry.resetFrames.receive h


end Quic.OnStreamWrite.ARM64
