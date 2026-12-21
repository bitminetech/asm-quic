import Proofs.QuicFramesOutARM64ResetPing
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


def probeCleared (q : Quic.FramesOut.State) :=
  Update.keys.set q (q.app.gate.spaceFlags &&& ~~~8)

def pingSent (q : Quic.FramesOut.State) :=
  probeCleared (Update.flags.set (elicited (extend q [1])) (q.app.flags &&& ~~~8192))

theorem clearOnlyProbe (e : Loaded l a) (h : Live a s 1148 q) :
    ∃ t, Path engine os.profile a.b (clearProbeLog a.b) s t ∧ Live a t 1160 (probeCleared q) := by
  obtain ⟨act,m,bank,view⟩ := h
  obtain ⟨t,path,done,saved⟩ := clearProbeControl e act bank view.spaceFlags
  exact ⟨t,path,done,_,saved,view.store e.geometry .keys (q.app.gate.spaceFlags &&& ~~~8) (by simp)⟩

noncomputable def pingWriteTrace (α : Type) (a : Invocation os) (n : Nat) :=
  ((((pingTagLog a.b n).map Observation.step ++
    (pingPointLog os.profile a.b).map Observation.step) ++ markPath α os.profile a.b a.calls .ping) ++
    (clearPendingPingLog a.b).map Observation.step) ++ (clearProbeLog a.b).map Observation.step

theorem pingWriteOnly (α : Type) (a : Invocation os) (n : Nat) :
    OnlyCalls (fun k => k = .mark) (pingWriteTrace α a n) :=
  .append (.append (.append (.append (.steps _ _) (.steps _ _)) (markOnly α a .ping))
    (.steps _ _)) (.steps _ _)

theorem pingWriteCost {α : Type} (charge : α → Nat) (a : Invocation os) (n : Nat) :
    cost (markCharge charge) (pingWriteTrace α a n) ≤ 20 := by
  have mark := markCost charge os.profile a.b a.calls .ping
  simp only [pingWriteTrace,costAppend,costSteps]
  have h1 : (pingTagLog a.b n).length ≤ 3 := Nat.le_of_ble_eq_true rfl
  have h2 : (pingPointLog os.profile a.b).length ≤ 2 := Nat.le_of_ble_eq_true rfl
  have h3 : (clearPendingPingLog a.b).length ≤ 5 := Nat.le_of_ble_eq_true rfl
  have h4 : (clearProbeLog a.b).length ≤ 3 := Nat.le_of_ble_eq_true rfl
  omega

theorem writePing (e : Loaded l a) (flag : MarkImage a) (rest : Children Arm64.State)
    (h : Live a s 1120 q) (fit : a.b.start + q.app.wire.length < 1184) :
    ∃ t, Route engine os.profile a.b (markChildren a rest) (pingWriteTrace rest.Log a q.app.wire.length) s t ∧
      Live a t 1160 (pingSent q) := by
  obtain ⟨act,m,bank,view⟩ := h
  obtain ⟨v,tag,active,wrote⟩ := pingTag e act fit
  obtain ⟨m₁,b₁,d₁⟩ := bank.extendView e.geometry view (xs := [1]) fit wrote.single
  obtain ⟨w,point,args⟩ := pingPoint e active b₁
  obtain ⟨u,m₂,mark,last,change,word,out⟩ := throughMark e flag rest args d₁.packetFlags
  have d₂ := d₁.elicited e.geometry change word
  obtain ⟨y,path,done,saved⟩ := clearPendingPingControl e last out d₂.flags
  have d₃ := d₂.store e.geometry .flags (q.app.flags &&& ~~~8192) (by simp)
  have live : Live a y 1148
      (Update.flags.set (elicited (extend q [1])) (q.app.flags &&& ~~~8192)) := by
    refine ⟨?_,_,saved,d₃⟩
    change Active a y 1148 (extend q [1]).app.wire.length
    rw [show (extend q [1]).app.wire.length = q.app.wire.length + 1 by simp [extend]]
    exact done
  obtain ⟨t,probe,res⟩ := clearOnlyProbe e live
  exact ⟨t,.append (.append (.append (.append (.block tag (pingTagScope e fit))
    (.block point (pingPointScope e))) mark) (.block path (clearPendingPingScope e)))
    (.block probe (clearProbeScope e)),res⟩

end Quic.FramesOut.ARM64
