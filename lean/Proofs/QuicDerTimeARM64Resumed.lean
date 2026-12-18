import Proofs.QuicDerTimeARM64Retain

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def digitLog (b : Buffers) (x : Input) (n i : Nat) (os : OS) : Observation :=
  .digits (Quic.DerDigits.ARM64.trace (fieldKey os.profile b i (piece x n i)))

structure Resumed (a : Invocation os) (s t : State) (n i : Nat) : Prop where
  frame : Framed a t
  bank : Bank a (bytes t.mem)
  parsed : Parsed os.profile a.b a.input n (i+1) (bytes t.mem)
  pc : t.pc = a.b.resume os.profile
  stack : t.sp = frameBase (buffers a)
  live : t.status = .Running
  kept : Quic.DerDigits.ARM64.Frame s t

theorem runDigits (e : Loaded load a) {n i : Nat} (shape : Shape a.input n) (hi : i < 6)
    (f : Framed a s) (bank : Bank a (bytes s.mem))
    (prior : Parsed os.profile a.b a.input n i (bytes s.mem))
    (stage : Staged a s i (piece a.input n i)) :
    ∃ t, Route engine os.profile a.b (children os a.callee) [digitLog a.b a.input n i os] s t ∧
      Resumed a s t n i := by
  obtain ⟨key,loaded⟩ := stagedEntry e hi (shape.fits hi) stage
  obtain ⟨t,path,pc,_,live,kept,mem⟩ := applyDigits os a.callee a.b s stage.pc loaded _ key
  rw [e.link.resume] at pc
  rw [stage.dest] at mem
  obtain ⟨post,bytesEq⟩ := store_at e f (t := t) (w := value a.input n i)
    (.inr (e.geometry.fieldWrite hi)) mem
  have sp : t.sp = frameBase (buffers a) := by
    have h := congrArg State.sp kept.2
    change t.sp = s.sp at h
    rw [h,stage.stack,frame_eq _ os]
    cases os <;> simp [Buffers.childSP,Quic.DerDigits.ARM64.OS.profile,Profile.stack]
  refine ⟨t,path,post,?_,?_,pc,sp,live,kept⟩
  · rw [bytesEq]
    exact bank_update e bank (LocalChange.result e.geometry hi _)
  · rw [bytesEq]
    exact prior.next e.geometry hi

end Quic.DerTime.ARM64
