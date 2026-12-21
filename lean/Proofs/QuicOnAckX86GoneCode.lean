import Proofs.QuicOnAckX86AtGone
import Proofs.QuicOnAckGonePerm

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

theorem AtGone.incoming (h : AtGone a m slots v s) (e : Loaded l a) :
    RecordGone.Registered.callerBinding (a.calls (Call.retire.index os.profile)) (goneBuffers os.profile a.b) s.mem.read := by
  have im : readsImage s.mem.read a.b.entry (fetchImage os.profile) := by
    rw [show fetchImage os.profile = x86Image by cases os <;> rfl]
    exact (h.frame.text e).wrapper
  exact goneCaller e.geometry e.incoming.1 e.located e.link im

theorem AtGone.stable (h : AtGone a m slots v s) : GoneStable a s :=
  h.frame

theorem AtGone.image (h : AtGone a m slots v s) (e : Loaded l a) (z : GoneImage a) :
    readsImage s.mem.read (a.calls (Call.retire.index os.profile)).actualEntry RecordGone.Registered.x86Image := by
  intro i hi
  rw [← z.image i hi]
  rw [← Call.retire.target e.located]
  let text := (goneBuffers os.profile a.b).code os.profile
  have pos : i < text.size := by cases os <;> exact hi
  have hit := offset_in z.installed.1 (show inside text text.base text.size from
    ⟨Nat.le_refl _,Nat.le_refl _⟩) pos
  exact h.frame _ (z.installed.2.2 _ hit).notWritable

end Quic.OnAck.X86_64
