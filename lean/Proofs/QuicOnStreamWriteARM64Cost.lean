import Proofs.QuicOnStreamWriteARM64Plan

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open Quic.Slot.Registered (Obs)
attribute [local irreducible] readLE Input.chunk Input.offset Input.flags Input.Ignored Input.Fits
  Input.tail Input.count allocEvents copyEvents

theorem prefix_bound {es : List Obs} (h : LookupLog a es) :
    cost (prefixLog a.b a.x es) ≤ 100 := by
  have len := lookup_length h
  have entry : (entryLog a.b).length ≤ 18 := by simp [entryLog,pushLog,connectLog,lookupLog]
  have gate : (gateLog a.b a.x).length ≤ 12 := by
    unfold gateLog
    split <;> try split
    all_goals simp [offsetLog,flagLog,countLog]
  have test : (checkLog a.b a.x).length ≤ 20 := by
    unfold checkLog; split <;> simp [spanLog,queueLog]
  unfold prefixLog lookupTrace
  split <;> simp only [cost_append,cost_steps,cost_one,cost_nil,Observation.cost] <;> omega

theorem alloc_bound (len : (allocEvents a).length ≤ 1400) :
    cost (allocationLog a) ≤ 1420 := by
  simp only [allocationLog,cost_append,cost_steps,cost_one,Observation.cost]
  simp only [stageLog,allocCallLog,replyLog,List.length_append,List.length_cons,List.length_nil]
  omega

theorem queued_bound (len : (copyEvents a).length ≤ 7 * a.x.count + 9) :
    cost (successLog a) ≤ 48 + 7 * a.x.count := by
  simp only [successLog,enqueueLog,cost_append,cost_steps,cost_one,Observation.cost]
  unfold chainLog
  split <;> simp only [initLog,payloadLog,copyCallLog,inspectLog,attachLog,extendLog,publishLog,
    List.length_append,List.length_cons,List.length_nil] <;> omega

theorem reject_bound {es} (h : Rejection a es) :
    cost (rejectPath a es) ≤ 140 + 2424 * (a.x.tx.length + a.x.rx.length) := by
  obtain ⟨_,_,_,len⟩ := h
  simp only [rejectPath,cost_append,cost_steps,cost_one,Observation.cost]
  simp only [rejectLog,List.length_cons,List.length_nil]
  omega

theorem final_bound (a : Invocation os) :
    cost ((finalLog a.b).map Observation.step) ≤ 14 := by
  rw [cost_steps]
  simp [finalLog,exitLog]

end Quic.OnStreamWrite.ARM64
