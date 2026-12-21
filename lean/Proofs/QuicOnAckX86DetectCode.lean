import Proofs.QuicOnAckX86AtDetect
import Proofs.QuicOnAckDetectPerm

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v : Address}
open Quic.StreamFree.Registered (readsImage)

theorem AtDetect.incoming (h : AtDetect a m slots v s) (e : Loaded l a) :
    DetectLoss.Registered.callerBinding (a.calls (Call.detect.index os.profile)) (detectBuffers os.profile a.b) s.mem.read := by
  have im : readsImage s.mem.read a.b.entry (fetchImage os.profile) := by
    rw [show fetchImage os.profile = x86Image by cases os <;> rfl]
    exact (h.frame.text e).wrapper
  exact detectCaller e.geometry e.incoming.1 e.located e.link im

theorem AtDetect.stable (h : AtDetect a m slots v s) : DetectStable a s :=
  h.frame

theorem AtDetect.image (h : AtDetect a m slots v s) (e : Loaded l a) (z : DetectImage a) :
    readsImage s.mem.read (a.calls (Call.detect.index os.profile)).actualEntry DetectLoss.Registered.x86Image := by
  intro i hi
  rw [← z.image i hi]
  rw [← Call.detect.target e.located]
  let text := (detectBuffers os.profile a.b).code os.profile
  have pos : i < text.size := by cases os <;> exact hi
  have hit := offset_in z.installed.1 (show inside text text.base text.size from
    ⟨Nat.le_refl _,Nat.le_refl _⟩) pos
  exact h.frame _ (z.installed.2.2 _ hit).notWritable

end Quic.OnAck.X86_64
