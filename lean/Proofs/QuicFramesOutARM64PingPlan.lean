import Proofs.QuicFramesOutARM64PingWords
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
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

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


open Quic.StreamFree.Registered (written)
variable {t : Arm64.State}


abbrev wantsPing (b : Buffers) (q : Quic.FramesOut.State) :=
  q.app.gate.spaceFlags &&& 8 ≠ 0 ∨ (b.space = 2 ∧ q.app.flags &&& 8192 ≠ 0)

abbrev needGate (b : Buffers) (q : Quic.FramesOut.State) :=
  wantsPing b q ∧ b.start + q.app.wire.length < 1184

def pingChoiceLog (b : Buffers) (q : Quic.FramesOut.State) :=
  probeTestLog b ++ if q.app.gate.spaceFlags &&& 8 ≠ 0 then [] else
    pingSpaceLog b ++ if b.space ≠ 2 then [] else pingPendingLog b

def pingPlanLog (b : Buffers) (q : Quic.FramesOut.State) :=
  pingChoiceLog b q ++ if wantsPing b q then pingRoomLog b else []

theorem pingChoice (e : Loaded l a) (h : Live a s 1040 q) :
    let log := pingChoiceLog a.b q
    ∃ t, Path engine os.profile a.b log s t ∧ Scoped os.profile a.b log ∧
      Live a t (if wantsPing a.b q then 1072 else 1160) q := by
  obtain ⟨u,test,first⟩ := probeTestLive e h
  dsimp only
  unfold pingChoiceLog wantsPing
  by_cases probe : q.app.gate.spaceFlags &&& 8 ≠ 0
  · rw [if_pos probe] at first ⊢
    rw [List.append_nil,if_pos (Or.inl probe)]
    exact ⟨u,test,probeTestScope e,first⟩
  rw [if_neg probe] at first ⊢
  obtain ⟨v,path,same,next⟩ := pingSpace e first.1
  have second := first.advance same next
  by_cases space : a.b.space ≠ 2
  · rw [if_pos space] at second ⊢
    rw [List.append_nil,if_neg (fun h => h.elim probe (fun k => space k.1))]
    exact ⟨v,test.append path,(probeTestScope e).append (pingSpaceScope e),second⟩
  rw [if_neg space] at second ⊢
  obtain ⟨t,pend,last⟩ := pingPendingLive e second
  refine ⟨t,test.append (path.append pend),
    (probeTestScope e).append ((pingSpaceScope e).append (pingPendingScope e)),?_⟩
  by_cases zero : q.app.flags &&& 8192 = 0
  · rw [if_pos zero] at last
    rw [if_neg (fun h => h.elim probe (fun k => k.2 zero))]
    exact last
  · rw [if_neg zero] at last
    rw [if_pos (Or.inr ⟨Classical.byContradiction space,zero⟩)]
    exact last

theorem pingPlan (e : Loaded l a) (h : Live a s 1040 q) :
    let log := pingPlanLog a.b q
    ∃ t, Path engine os.profile a.b log s t ∧ Scoped os.profile a.b log ∧
      Live a t (if needGate a.b q then 1080 else 1160) q := by
  obtain ⟨u,test,scope,next⟩ := pingChoice e h
  dsimp only
  unfold pingPlanLog needGate
  by_cases want : wantsPing a.b q
  · rw [if_pos want] at next ⊢
    have fit : a.b.start + q.app.wire.length ≤ 1184 := by
      obtain ⟨_,_,_,dv⟩ := next
      exact dv.room
    obtain ⟨t,path,same,last⟩ := pingRoom e next.1 fit
    refine ⟨t,test.append path,scope.append (pingRoomScope e),next.advance same ?_⟩
    by_cases full : 1184 ≤ a.b.start + q.app.wire.length
    · rw [if_pos full] at last
      rw [if_neg (fun w => Nat.not_lt.mpr full w.2)]
      exact last
    · rw [if_neg full] at last
      rw [if_pos (And.intro want (Nat.lt_of_not_ge full))]
      exact last
  · rw [if_neg want] at next ⊢
    rw [List.append_nil,if_neg (fun w => want w.1)]
    exact ⟨u,test,scope,next⟩

theorem pingPlanBound (b : Buffers) (q : Quic.FramesOut.State) :
    (pingPlanLog b q).length ≤ 11 := by
  unfold pingPlanLog pingChoiceLog
  have h1 : (probeTestLog b).length ≤ 3 := Nat.le_of_ble_eq_true rfl
  have h2 : (pingSpaceLog b).length ≤ 2 := Nat.le_of_ble_eq_true rfl
  have h3 : (pingPendingLog b).length ≤ 4 := Nat.le_of_ble_eq_true rfl
  have h4 : (pingRoomLog b).length ≤ 2 := Nat.le_of_ble_eq_true rfl
  (repeat' first | split) <;> simp only [List.length_append,List.length_nil] <;> omega

end Quic.FramesOut.ARM64
