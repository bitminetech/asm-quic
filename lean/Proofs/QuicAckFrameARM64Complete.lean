import Proofs.QuicAckFrameRoute
import Proofs.QuicAckFrameARM64Finish

namespace Quic.AckFrame.ARM64

open Arm64
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

open Quic.Put24.Contract (Profile)

noncomputable def history (p : Profile) (b : Buffers) {x : Input} (hv : Valid x) :
    List (Observation CallLog) :=
  (entryLog b).map Observation.step ++
    if room x < 40 then
      (skipLog b ++ (answerLog b ++ exitLog b)).map Observation.step
    else
      buildLog p b hv ++ (readyLog b ++ (answerLog b ++ exitLog b)).map Observation.step

structure Completed (a : Invocation os) (z : Environment a) (x : Input)
    (hv : Valid x) (t : State) : Prop where
  walk : Route engine os.profile a.b (children a) (history os.profile a.b hv) a.initial t
  saved : ∃ m, Done 0 a m t
  reported : outcome a.b (original a) (bytes t.mem) x

theorem Completed.returned (e : Loaded l a) {z : Environment a} {hv : Valid x}
    (h : Completed a z x hv t) :
    First engine os.profile a.b (children a) a.initial t ∧
    ∀ u, First engine os.profile a.b (children a) a.initial u → t = u := by
  obtain ⟨_,d⟩ := h.saved
  exact h.walk.complete e.geometry.separate deterministic (congrArg some d.pc)

theorem executeFrame (e : Loaded l a) (z : Environment a) (h : Inputs a.b (original a) x) :
    ∃ t, Completed a z x h.valid t := by
  obtain ⟨s,r,p,q⟩ := beginFrame e h
  have introRun : Route engine os.profile a.b (children a) ((entryLog a.b).map Observation.step) a.initial s :=
    Route.block r (entryScope e)
  have last := (answerScope e).append (exitScope e)
  by_cases small : room x < 40
  · rw [afterTest,if_pos small] at p
    obtain ⟨t,w,d⟩ := skipFrame e p q.core
    refine ⟨t,?_,⟨_,d⟩,?_⟩
    · rw [history,if_pos small]
      exact introRun.append (Route.block w ((skipScope e).append last))
    · rw [d.view]
      have ref : reference x = .ok [] := by rw [reference,if_pos small]
      have result := packet.answer (x := x) (xs := []) e.geometry (packet.empty h.valid.offset q.view) ref
      simp only [List.isEmpty_nil,if_true] at result
      exact result
  · have ok := Nat.le_of_not_lt small
    obtain ⟨u,b,pu,c⟩ := buildFrame e z h p q ok
    obtain ⟨t,w,d⟩ := finishFrame e pu c
    refine ⟨t,?_,⟨_,d⟩,?_⟩
    · rw [history,if_neg small]
      exact introRun.append (b.append (Route.block w ((readyScope e).append last)))
    · have result := packet.answer (x := x) (xs := payload h.valid) e.geometry c.pkt (encoded h.valid ok)
      have ne : (payload h.valid).isEmpty = false := by
        have pos := (payload_fits h.valid ok).1
        cases eq : payload h.valid with
        | nil => rw [eq] at pos;exact (Nat.lt_irrefl _ pos).elim
        | cons => rfl
      rw [ne,if_neg (by decide)] at result
      rw [d.view]
      exact result

end Quic.AckFrame.ARM64
