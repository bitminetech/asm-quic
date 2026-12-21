import Proofs.QuicOnAckARM64AtGone
import Proofs.QuicOnAckGonePerm
import Proofs.QuicRecordGoneARM64Memory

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

theorem AtGone.incoming (h : AtGone a m slots v s) (e : Loaded l a) :
    RecordGone.Registered.callerBinding (a.calls (Call.retire.index os.profile)) (goneBuffers os.profile a.b) s.mem.read8 := by
  have im : readsImage s.mem.read8 a.b.entry (fetchImage os.profile) := by
    exact (h.frame.text e).linked
  exact goneCaller e.geometry e.incoming.1 e.located e.link im

theorem AtGone.stable (h : AtGone a m slots v s) : GoneStable a s :=
  ⟨h.frame.1,h.frame.2⟩

theorem AtGone.image (h : AtGone a m slots v s) (e : Loaded l a) (z : GoneImage a) :
    RecordGone.ARM64.HasImage (a.calls (Call.retire.index os.profile)).actualEntry s.mem := by
  apply RecordGone.ARM64.keep_image h.frame z.image
  intro i hi
  rw [← Call.retire.target e.located]
  let text := (goneBuffers os.profile a.b).code os.profile
  have pos : i < text.size := by cases os <;> exact hi
  have hit := offset_in z.installed.1 (show inside text text.base text.size from
    ⟨Nat.le_refl _,Nat.le_refl _⟩) pos
  exact (z.installed.2.2 _ hit).notWritable

end Quic.OnAck.ARM64
