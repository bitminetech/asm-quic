import Proofs.QuicFramesOutRISCV64ResetPing
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutCryptoPlan

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

variable {q : Quic.FramesOut.State}


open Quic.StreamFree.Registered (written)
variable {t : RAMMachine}


def probeCleared (q : Quic.FramesOut.State) :=
  Update.keys.set q (q.app.gate.spaceFlags &&& ~~~8)

def pingSent (q : Quic.FramesOut.State) :=
  probeCleared (Update.flags.set (elicited (extend q [1])) (q.app.flags &&& ~~~8192))

theorem clearOnlyProbe (e : Loaded l a) (h : Live l a s 958 q) :
    ∃ t, Path engine .linuxRV a.b (clearProbeLog a.b) s t ∧ Live l a t 970 (probeCleared q) := by
  obtain ⟨act,m,bank,view⟩ := h
  obtain ⟨t,path,done,saved⟩ := clearProbeControl e act bank view.spaceFlags
  exact ⟨t,path,done,_,saved,view.store e.geometry .keys (q.app.gate.spaceFlags &&& ~~~8) (by simp)⟩

noncomputable def pingWriteTrace (α : Type) (a : Invocation) (n : Nat) :=
  ((((pingTagLog a.b n).map Observation.step ++
    (pingPointLog a.b).map Observation.step) ++ markPath α .linuxRV a.b a.calls .ping) ++
    (clearPendingPingLog a.b).map Observation.step) ++ (clearProbeLog a.b).map Observation.step

theorem pingWriteOnly (α : Type) (a : Invocation) (n : Nat) :
    OnlyCalls (fun k => k = .mark) (pingWriteTrace α a n) :=
  .append (.append (.append (.append (.steps _ _) (.steps _ _)) (markOnly α a .ping))
    (.steps _ _)) (.steps _ _)

theorem pingWriteCost {α : Type} (charge : α → Nat) (a : Invocation) (n : Nat) :
    cost (markCharge charge) (pingWriteTrace α a n) ≤ 20 := by
  have mark := markCost charge .linuxRV a.b a.calls .ping
  simp only [pingWriteTrace,costAppend,costSteps]
  have h1 : (pingTagLog a.b n).length ≤ 3 := Nat.le_of_ble_eq_true rfl
  have h2 : (pingPointLog a.b).length ≤ 2 := Nat.le_of_ble_eq_true rfl
  have h3 : (clearPendingPingLog a.b).length ≤ 5 := Nat.le_of_ble_eq_true rfl
  have h4 : (clearProbeLog a.b).length ≤ 3 := Nat.le_of_ble_eq_true rfl
  omega

theorem writePing (e : Loaded l a) (flag : MarkImage a) (rest : Children RAMMachine)
    (h : Live l a s 926 q) (fit : a.b.start + q.app.wire.length < 1184) :
    ∃ t, Route engine .linuxRV a.b (markChildren a rest) (pingWriteTrace rest.Log a q.app.wire.length) s t ∧
      Live l a t 970 (pingSent q) := by
  obtain ⟨act,m,bank,view⟩ := h
  obtain ⟨v,tag,active,wrote⟩ := pingTag e act fit
  obtain ⟨m₁,b₁,d₁⟩ := bank.extendView e.geometry view (xs := [1]) fit wrote.single
  obtain ⟨w,point,args⟩ := pingPoint e active b₁
  obtain ⟨u,m₂,mark,last,change,word,out⟩ := throughMark e flag rest args d₁.packetFlags
  have d₂ := d₁.elicited e.geometry change word
  obtain ⟨y,path,done,saved⟩ := clearPendingPingControl e last out d₂.flags
  have d₃ := d₂.store e.geometry .flags (q.app.flags &&& ~~~8192) (by simp)
  have live : Live l a y 958
      (Update.flags.set (elicited (extend q [1])) (q.app.flags &&& ~~~8192)) := by
    refine ⟨?_,_,saved,d₃⟩
    change Active l a y 958 (extend q [1]).app.wire.length
    rw [show (extend q [1]).app.wire.length = q.app.wire.length + 1 by simp [extend]]
    exact done
  obtain ⟨t,probe,res⟩ := clearOnlyProbe e live
  exact ⟨t,.append (.append (.append (.append (.block tag (pingTagScope e fit))
    (.block point (pingPointScope e))) mark) (.block path (clearPendingPingScope e)))
    (.block probe (clearProbeScope e)),res⟩

end Quic.FramesOut.RISCV64
