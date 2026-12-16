import Expected.QuicHandshakeCompleteARM64DiscardCode
import Proofs.QuicHandshakeCompleteARM64Start
import Proofs.QuicHandshakeCompleteDiscardLink

namespace Quic.HandshakeComplete.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : State}

structure DiscardArgs (a : Invocation os) (s : State) : Prop extends Launched a .discard s where
  state : reg s 0 = (buffers a).state
  request : reg s 1 = (buffers a).arg os.profile

def actual (a : Invocation os) (d : Children l) (s : State) : DiscardSpace.Registered.Buffers :=
  ⟨(d.load .discard).actualEntry,reg s 0,reg s 1,s.sp,reg s 30,a.extent⟩

abbrev ActualInput (a : Invocation os) (d : Children l) (s : State) :=
  DiscardSpace.Registered.Input (bytes s.mem) (actual a d s)

def discardCall (a : Invocation os) (d : Children l) (s : State) (i : ActualInput a d s) :
    DiscardSpace.Machine.ARM64.Invocation os := ⟨s,d.load .discard,a.extent,i⟩

theorem DiscardArgs.layout (h : DiscardArgs a s) (e : Loaded l a) (d : Children l) :
    actual a d s = discardBuffers (buffers a) d := by
  unfold actual discardBuffers
  rw [continuation_eq (bound_calls e d)]
  rw [h.link,h.state,h.request,h.sp]
  rw [Buffers.childSP,frame_base,show os.profile.stack = 0 by cases os <;> rfl]
  simp [frame,buffers]

def DiscardArgs.input (h : DiscardArgs a s) (e : Loaded l a) (d : Children l)
    (i : DiscardSpace.Registered.Input (bytes s.mem) (discardBuffers (buffers a) d)) : ActualInput a d s := by
  unfold ActualInput
  rw [h.layout e d]
  exact i

theorem DiscardArgs.pc_eq (h : DiscardArgs a s) (e : Loaded l a) (d : Children l) :
    s.pc = (d.load .discard).actualEntry := by
  rw [destination (bound_calls e d)]
  exact h.pc

end Quic.HandshakeComplete.Machine.ARM64
