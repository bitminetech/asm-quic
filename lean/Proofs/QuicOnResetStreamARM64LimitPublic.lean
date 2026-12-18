import Proofs.QuicOnResetStreamARM64LimitSetup
import Proofs.QuicOnResetStreamLimitScopes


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

def limitOS : OS → Quic.RxLimits.ARM64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

theorem limitProfile (os : OS) : (limitOS os).profile = os.profile := by
  cases os <;> rfl

def limitLoad (a : Invocation os) : Load (limitOS os).profile :=
  (limitProfile os).symm ▸ a.calls.limits

theorem limitLoadEq (a : Invocation os) : HEq (limitLoad a) a.calls.limits := by
  cases os <;> rfl

theorem limitEntry (e : Loaded load a) : (limitLoad a).actualEntry = a.b.limitsEntry := by
  have loc := e.located.limits
  cases os <;> exact loc.symm

theorem limitResume (e : Loaded load a) :
    RxLimits.returnPC (limitLoad a) = a.b.limitsResume os.profile := by
  have h := limitReturn e.located e.link e.incoming.1
  cases os <;> exact h

theorem limitArgs {m : Bytes} (k : Limiting a m s) :
    Quic.RxLimits.ARM64.buffers s = limitBuffers a.input := by
  unfold Quic.RxLimits.ARM64.buffers
  change RxLimits.Buffers.mk (reg s 0) (reg s 1) (reg s 2) (reg s 3) = _
  rw [k.slot,k.owner,k.receive,k.dest]
  rfl

variable {m : Bytes}

theorem limitPublic (e : Loaded load a) (k : Limiting a m s)
    (nz : (resolved a.input).offset ≠ 0)
    (same : PeerStream.Registered.Agree a.b.extent (view m a.b.state) (resolved a.input).arena) :
    Quic.RxLimits.ARM64.publicKey (os := limitOS os) (limitLoad a) s =
      limitKey a.input os.profile := by
  have agree := (k.view.agree e.geometry).trans same
  obtain ⟨state,req⟩ := limitRead a.input e.geometry nz s.mem.read64
    (read_word s.mem) (Framed.requestSame e k.frame) agree
  unfold Quic.RxLimits.ARM64.publicKey
  rw [limitEntry e,limitResume e,k.sp,limitArgs k,state,req]
  rfl

end Quic.OnResetStream.ARM64
