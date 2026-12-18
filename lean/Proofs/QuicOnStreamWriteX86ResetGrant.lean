import Proofs.QuicOnStreamWriteX86EnterReset
import Proofs.QuicOnStreamWriteResetInput
import Proofs.QuicStreamResetLocalGeometry
import Proofs.QuicStreamDropChild

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.StreamFree.Registered (subinside)

abbrev ResetInput (a : Invocation os) (s : Cpu) :=
  StreamResetLocal.Registered.Input (bytes s.mem) (a.b.resetBuffers os.profile)

def resetCall (a : Invocation os) (s : Cpu) (i : ResetInput a s) : Quic.StreamResetLocal.X86_64.Invocation os :=
  ⟨s,a.calls.reset,a.calls.drop,a.calls.release,a.b.resetBuffers os.profile,
    a.readable,a.writable,a.executable,i⟩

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


end Quic.OnStreamWrite.X86_64
