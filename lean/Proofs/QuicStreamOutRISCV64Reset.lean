import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64DataFlags

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


open Quic.HeapFree.RISCV64 (Condition)
variable {tag : Address} {ans : StreamFrame.Result}

variable {i j : Nat} {t : RAMMachine}

theorem DataAt.flags (e : Loaded l a) (h : DataAt l a s i q) :
    guardWord a.b s a = q.flags.toBitVec := by
  obtain ⟨_,m,bank,data⟩ := h
  have valid := subvalid e.geometry.state e.geometry.flagRange.1
  exact (mappedWord valid rfl).trans (bank.flagValue e.geometry data.flags)

theorem DataAt.step (h : DataAt l a s i q) (next : Active l a t j q.wire.length)
    (same : t.mem = s.mem) : DataAt l a t j q := by
  obtain ⟨_,m,bank,data⟩ := h
  exact ⟨next,m,by rw [bytes_mem_congr (a := a) same];exact bank,data⟩

theorem checkResetSent (e : Loaded l a) (c : Children RAMMachine) (h : DataAt l a s 638 q) :
    ∃ t, Route engine .linuxRV a.b c ((resetFlagLog a.b).map Observation.step) s t ∧
      DataAt l a t (if q.has 2048 then 998 else 654) q := by
  obtain ⟨t,path,same,active⟩ := resetFlag e h.1 (h.flags e)
  simp only [hasMask,decide_eq_true_eq]
  exact ⟨_,.block path (resetFlagScope e),h.step active same⟩

theorem checkFinLost (e : Loaded l a) (c : Children RAMMachine) (h : DataAt l a s 726 q) :
    ∃ t, Route engine .linuxRV a.b c ((retryFlagLog a.b).map Observation.step) s t ∧
      DataAt l a t (if q.has 128 then 738 else 772) q := by
  obtain ⟨t,path,same,active⟩ := retryFlag e h.1 (h.flags e)
  simp only [hasMask,decide_eq_true_eq,ite_not]
  exact ⟨_,.block path (retryFlagScope e),h.step active same⟩

theorem resetExit (e : Loaded l a) (c : Children RAMMachine)
    (h : Scheduled l a s 638 (controls a.b.q (startState a.b (bytes a a.initial))))
    (reset : (controls a.b.q (startState a.b (bytes a a.initial))).has 2048 = true) :
    let q := outcome a.b (wordAt (bytes a a.initial)) (byteView (bytes a a.initial))
    ∃ t, Route engine .linuxRV a.b c
        ((resetFlagLog a.b).map Observation.step ++ exitLog c.Log a.b) s t ∧
      restores a t ∧ HasWord t 10 0 ∧
      Delivery a.b (byteView (bytes a a.initial)) q 0 (wordAt (bytes a t)) (byteView (bytes a t)) ∧
      DataKeep .linuxRV a.b (bytes a a.initial) (bytes a t) := by
  intro result
  obtain ⟨u,head,next⟩ := checkResetSent e c (h.toData e)
  rw [if_pos reset] at next
  have eq : result = controls a.b.q (startState a.b (bytes a a.initial)) := by
    unfold result outcome reference
    exact if_pos reset
  rw [eq]
  obtain ⟨t,tailPath,done⟩ := completeExit e c next
  exact ⟨_,head.append tailPath,done⟩

end Quic.StreamOut.RISCV64
