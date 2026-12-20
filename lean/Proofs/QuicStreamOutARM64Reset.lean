import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64DataFlags

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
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
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

variable {i j : Nat} {t : Arm64.State}

theorem DataAt.flags (e : Loaded l a) (h : DataAt a s i q) :
    guardWord a.b s = q.flags.toBitVec := by
  obtain ⟨_,m,bank,data⟩ := h
  have valid := subvalid e.geometry.state e.geometry.flagRange.1
  exact (Quic.TPWrite.ARM64.read_word _ _ valid).trans (bank.flagValue e.geometry data.flags)

theorem DataAt.step (h : DataAt a s i q) (next : Active a t j q.wire.length)
    (same : t.mem = s.mem) : DataAt a t j q := by
  obtain ⟨_,m,bank,data⟩ := h
  exact ⟨next,m,by rw [same];exact bank,data⟩

theorem checkResetSent (e : Loaded l a) (c : Children Arm64.State) (h : DataAt a s 816 q) :
    ∃ t, Route engine os.profile a.b c ((resetFlagLog a.b).map Observation.step) s t ∧
      DataAt a t (if q.has 2048 then 1216 else 828) q := by
  obtain ⟨t,path,same,active⟩ := resetFlag e h.1 (h.flags e)
  simp only [hasMask,decide_eq_true_eq]
  exact ⟨_,.block path (resetFlagScope e),h.step active same⟩

theorem checkFinLost (e : Loaded l a) (c : Children Arm64.State) (h : DataAt a s 912 q) :
    ∃ t, Route engine os.profile a.b c ((retryFlagLog a.b).map Observation.step) s t ∧
      DataAt a t (if q.has 128 then 924 else 968) q := by
  obtain ⟨t,path,same,active⟩ := retryFlag e h.1 (h.flags e)
  simp only [hasMask,decide_eq_true_eq,ite_not]
  exact ⟨_,.block path (retryFlagScope e),h.step active same⟩

theorem resetExit (e : Loaded l a) (c : Children Arm64.State)
    (h : Scheduled a s 816 (controls a.b.q (startState a.b (bytes a.initial.mem))))
    (reset : (controls a.b.q (startState a.b (bytes a.initial.mem))).has 2048 = true) :
    let q := outcome a.b (wordAt (bytes a.initial.mem)) (byteView (bytes a.initial.mem))
    ∃ t, Route engine os.profile a.b c
        ((resetFlagLog a.b).map Observation.step ++ exitLog c.Log os.profile a.b) s t ∧
      restores a t ∧ reg t 0 = 0 ∧
      Delivery a.b (byteView (bytes a.initial.mem)) q 0 (wordAt (bytes t.mem)) (byteView (bytes t.mem)) ∧
      DataKeep os.profile a.b (bytes a.initial.mem) (bytes t.mem) := by
  intro result
  obtain ⟨u,head,next⟩ := checkResetSent e c (h.toData e)
  rw [if_pos reset] at next
  have eq : result = controls a.b.q (startState a.b (bytes a.initial.mem)) := by
    unfold result outcome reference
    exact if_pos reset
  rw [eq]
  obtain ⟨t,tailPath,done⟩ := completeExit e c next
  exact ⟨_,head.append tailPath,done⟩

end Quic.StreamOut.ARM64
