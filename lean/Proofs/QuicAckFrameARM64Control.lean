import Proofs.QuicAckFrameRoute
import Proofs.QuicAckFrameARM64Step
import Proofs.QuicAckFrameSaving

namespace Quic.AckFrame.ARM64

open Arm64
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def frameBase (p : Buffers) := p.sp - 144

def frame_eq (p : Buffers) (os : OS) : frameBase p = p.fp os.profile := by cases os <;> rfl

def saved (a : Invocation os) : List Address :=
  [reg a.initial 29, reg a.initial 30, reg a.initial 19, reg a.initial 20, reg a.initial 21, reg a.initial 22, reg a.initial 23, reg a.initial 24]

def saveBase (p : Buffers) := p.sp - 96

variable {v w : Address}

theorem Framed.word (e : Loaded load a) (f : Framed a s)
    (allowed : inside (buffers a).arena v 8 ∨
      inside ((buffers a).scratch os.profile) v 8)
    (store : t.mem = s.mem.write64 v w) : Framed a t := by
  apply f.extend
  rw [store]
  exact MemoryFrame.word _ _ _ (fun _ hi => e.geometry.write_byte (.inr allowed) hi)


theorem aligned_sp (e : Loaded load a) (stack : s.sp = frameBase (buffers a)) :
    s.spAligned = true := by
  apply Quic.StreamAdvance.ARM64.spAligned_of_mod
  rw [stack, frame_eq _ os]
  exact e.geometry.fp_aligned


theorem pushAligned (e : Loaded load a) (stack : s.sp = saveBase (buffers a)) :
    s.spAligned = true := by
  apply Quic.StreamAdvance.ARM64.spAligned_of_mod
  have mod := e.geometry.stackAlign
  rw [show os.profile.stack = 0 by cases os <;> rfl] at mod
  rw [stack,saveBase,buffers,BitVec.toNat_sub]
  rw [show (96 : Address).toNat = 96 by rfl]
  omega

end Quic.AckFrame.ARM64
