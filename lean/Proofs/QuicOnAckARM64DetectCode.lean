import Proofs.QuicOnAckARM64AtDetect
import Proofs.QuicOnAckDetectPerm
import Proofs.QuicDetectLossARM64Memory

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v : Address}
open Quic.StreamFree.Registered (readsImage)

theorem AtDetect.incoming (h : AtDetect a m slots v s) (e : Loaded l a) :
    DetectLoss.Registered.callerBinding (a.calls (Call.detect.index os.profile)) (detectBuffers os.profile a.b) s.mem.read8 := by
  have im : readsImage s.mem.read8 a.b.entry (fetchImage os.profile) := by
    exact (h.frame.text e).linked
  exact detectCaller e.geometry e.incoming.1 e.located e.link im

theorem AtDetect.stable (h : AtDetect a m slots v s) : DetectStable a s :=
  ⟨h.frame.1,h.frame.2⟩

theorem AtDetect.image (h : AtDetect a m slots v s) (e : Loaded l a) (z : DetectImage a) :
    DetectLoss.Machine.ARM64.HasImage (a.calls (Call.detect.index os.profile)).actualEntry s.mem := by
  apply DetectLoss.Machine.ARM64.keep_image h.frame z.image
  intro i hi
  rw [← Call.detect.target e.located]
  let text := (detectBuffers os.profile a.b).code os.profile
  have pos : i < text.size := by cases os <;> exact hi
  have hit := offset_in z.installed.1 (show inside text text.base text.size from
    ⟨Nat.le_refl _,Nat.le_refl _⟩) pos
  exact (z.installed.2.2 _ hit).notWritable

end Quic.OnAck.ARM64
