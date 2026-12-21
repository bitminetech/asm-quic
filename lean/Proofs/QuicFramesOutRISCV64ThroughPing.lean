import Proofs.QuicFramesOutRISCV64PingPlan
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


abbrev PingLog (α : Type) := Sum MayElicit.Contract.Observations (Sum MarkLog α)

def pingAllowed (q : Quic.FramesOut.State) := MayElicit.allowed {q.app.gate with needsReference := 0}

theorem pingResult (b : Buffers) (m : Bytes) (q : Quic.FramesOut.State) :
    ping (readRequest b m) q =
      if q.app.gate.packetFlags &&& 2 ≠ 0 then probeCleared q
      else if needGate b q ∧ pingAllowed q then pingSent q else q := by
  have eq : 0 < q.room (readRequest b m) ↔ b.start + q.app.wire.length < 1184 :=
    Nat.sub_pos_iff_lt
  unfold ping
  simp only [eq]
  simp only [readRequest,request,needGate,wantsPing,pingAllowed,and_assoc]
  rfl

noncomputable def pingTrace (α : Type) (a : Invocation) (ring : Load .linuxRV) (q : Quic.FramesOut.State) :
    List (Observation (PingLog α)) :=
  (packetTestLog a.b).map Observation.step ++
    if q.app.gate.packetFlags &&& 2 ≠ 0 then (clearProbeLog a.b).map Observation.step else
      (pingPlanLog a.b q).map Observation.step ++
        if needGate a.b q then
          admissionLog (Sum MarkLog α) a.b ring .ping ++
            if pingAllowed q then (pingWriteTrace α a q.app.wire.length).map (relabel Sum.inr) else []
        else []

theorem pingEqual {q' : Quic.FramesOut.State} (same : Same q q') {other : Invocation}
    (buf : a.b = other.b) (calls : a.calls = other.calls) (α : Type) (ring : Load .linuxRV) :
    pingTrace α a ring q = pingTrace α other ring q' := by
  unfold pingTrace pingWriteTrace pingPlanLog pingChoiceLog needGate wantsPing pingAllowed
  rw [buf,calls,same.app.gate,same.app.length,same.app.flags]

theorem throughPing (e : Loaded l a) (flag : MarkImage a) {ring : Load .linuxRV} (gate : GateImage a ring)
    (rest : Children RAMMachine) (h : Live l a s 854 q) (fixed : FixedGate a.b q.app.gate) :
    ∃ t, Route engine .linuxRV a.b (gateChildren a ring (markChildren a rest))
        (pingTrace rest.Log a ring q) s t ∧ Live l a t 970 (ping (readRequest a.b (bytes a a.initial)) q) ∧
      ∀ charge : rest.Log → Nat, cost (gateCharge (markCharge charge))
        (pingTrace rest.Log a ring q) ≤ 94 := by
  obtain ⟨u,test,scope,first⟩ := packetTest e h
  have head : (packetTestLog a.b).length ≤ 3 := Nat.le_of_ble_eq_true rfl
  have pre : Route engine .linuxRV a.b (gateChildren a ring (markChildren a rest))
      ((packetTestLog a.b).map Observation.step) s u := .block test scope
  rw [pingResult]
  unfold pingTrace
  by_cases old : q.app.gate.packetFlags &&& 2 ≠ 0
  · simp only [if_pos old] at first ⊢
    obtain ⟨t,path,out⟩ := clearOnlyProbe e first
    refine ⟨t,.append pre (.block path (clearProbeScope e)),out,fun charge => ?_⟩
    rw [costAppend,costSteps,costSteps]
    have tail : (clearProbeLog a.b).length ≤ 3 := Nat.le_of_ble_eq_true rfl
    omega
  simp only [if_neg old] at first ⊢
  obtain ⟨v,path,permit,next⟩ := pingPlan e first
  have bound := pingPlanBound a.b q
  have plan : Route engine .linuxRV a.b (gateChildren a ring (markChildren a rest))
      ((pingPlanLog a.b q).map Observation.step) u v := .block path permit
  by_cases need : needGate a.b q
  · rw [if_pos need] at next ⊢
    obtain ⟨w,run,afterGate,limit⟩ := checkAdmission e gate (markChildren a rest) .ping next fixed
    change Live l a w (if pingAllowed q then 926 else 970) q at afterGate
    by_cases go : pingAllowed q = true
    · rw [if_pos go] at afterGate
      rw [if_pos go,if_pos (And.intro need go)]
      obtain ⟨t,wrote,out⟩ := writePing e flag rest afterGate need.2
      have tail := wrote.liftCalls (d := gateChildren a ring (markChildren a rest)) Sum.inr
        (pingWriteOnly rest.Log a q.app.wire.length)
        (by rintro k rfl s t;exact Iff.rfl) (by rintro k rfl s t x h;exact h)
      refine ⟨t,.append pre (.append plan (.append run tail)),out,fun charge => ?_⟩
      rw [costAppend,costAppend,costAppend,costSteps,costSteps,
        costRelabel (gateCharge (markCharge charge)) (markCharge charge) Sum.inr (fun _ => rfl)]
      have pay := pingWriteCost charge a q.app.wire.length
      exact Nat.le_trans (Nat.add_le_add head (Nat.add_le_add bound
        (Nat.add_le_add (limit (markCharge charge)) pay))) (by decide)
    · rw [if_neg go] at afterGate
      rw [if_neg go,List.append_nil,if_neg (fun h => go h.2)]
      refine ⟨w,.append pre (.append plan run),afterGate,fun charge => ?_⟩
      rw [costAppend,costAppend,costSteps,costSteps]
      exact Nat.le_trans (Nat.add_le_add head (Nat.add_le_add bound
        (limit (markCharge charge)))) (by decide)
  · rw [if_neg need] at next ⊢
    rw [List.append_nil,if_neg (fun h => need h.1)]
    refine ⟨v,.append pre plan,next,fun charge => ?_⟩
    rw [costAppend,costSteps,costSteps]
    omega

end Quic.FramesOut.RISCV64
