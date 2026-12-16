import Expected.QuicConfirmARM64FreeEnv
import Proofs.QuicConfirmFreeLink
import Proofs.QuicDiscardSpaceRelease
import Proofs.QuicHeapFreeARM64
import Proofs.QuicConfirmARM64Request
import Proofs.QuicConfirmGeometry

namespace Quic.Confirm.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



variable {d : Children l}
open Quic.HeapAlloc (Heap readLE)
open Quic.DiscardSpace.Registered (ValidPayload)


theorem initial_align (e : Loaded l a) :
    (buffers a).sp.toNat % 16 = os.profile.stack := by cases os <;> exact e.stackAligned

theorem free_align (e : Loaded l a) : ((buffers a).childSP os.profile).toNat % 16 = 0 := by
  cases os <;> exact e.geometry.child_align e.stackAligned

theorem free_sp (p : Buffers) (os : OS) :
    p.childSP os.profile = frame p := by
  unfold Buffers.childSP;rw [frame_base,show os.profile.stack = 0 by cases os <;> rfl];simp [frame]

structure FreeStart (a : Invocation os) (s : State) : Prop extends Launched a Site.tls s where
  connPtr : HeapFree.ARM64.reg s 19 = connection a
  state : HeapFree.ARM64.reg s 0 = (buffers a).state
  source : HeapFree.ARM64.reg s 1 = ((buffers a).freeArg os.profile)

def freePayload (a : Invocation os) (s : State) : Nat :=
  readLE (bytes s.mem) ((buffers a).freeArg os.profile).toNat 8

theorem FreeStart.pointer (h : FreeStart a s) :
    HeapFree.ARM64.reg s 0 = (buffers a).state := by
  exact h.state

def FreeStart.invocation (h : FreeStart a s)
    (heap : Heap (arena a s) (buffers a).extent) : HeapFree.ARM64.Invocation :=
  ⟨s,(buffers a).extent,
    Quic.StreamDropRx.viewHeap heap (by rw [h.pointer]; exact fun _ _ => rfl)⟩

theorem FreeStart.args (h : FreeStart a s) (e : Loaded l a) (d : Children l)
    (heap : Heap (arena a s) (buffers a).extent) :
    HeapFree.ARM64.buffers (d.load Site.tls).actualEntry (h.invocation heap) =
      freeBuffers (buffers a) d := by
  have ret := continuation_eq (bound_calls e d) Site.tls

  dsimp only [HeapFree.ARM64.buffers,invocation,freeBuffers]
  rw [h.state,h.source,ret,show HeapFree.ARM64.reg s 30 = _ from h.link,h.sp]
  have sp : (buffers a).childSP os.profile = frame (buffers a) := free_sp _ os
  rw [sp]

theorem FreeStart.valid (h : FreeStart a s) (heap : Heap (arena a s) (buffers a).extent)
    (v : ValidPayload heap (freePayload a s)) (base : Address) :
    HeapFree.Registered.validOffset (bytes s.mem)
      (HeapFree.ARM64.buffers base (h.invocation heap)) (h.invocation heap).heap := by
  have src : HeapFree.ARM64.reg s 1 = (buffers a).freeArg os.profile := by
    exact h.source

  unfold HeapFree.Registered.validOffset
  have off : HeapFree.Registered.offsetWord (bytes s.mem)
      (HeapFree.ARM64.buffers base (h.invocation heap)) = freePayload a s := by
    change readLE (bytes s.mem) (HeapFree.ARM64.reg s 1).toNat 8 = _
    rw [src];rfl
  rw [off]
  rcases v with nil | ⟨b,pick⟩
  · exact .inl nil
  · refine .inr ⟨b,?_⟩
    exact pick

end Quic.Confirm.Machine.ARM64
