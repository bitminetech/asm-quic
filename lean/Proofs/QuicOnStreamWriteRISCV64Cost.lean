import Proofs.QuicOnStreamWriteRISCV64Plan

noncomputable section
namespace Quic.OnStreamWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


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

theorem final_bound (a : Invocation) :
    cost ((finalLog a.b).map Observation.step) ≤ 14 := by
  rw [cost_steps]
  simp [finalLog,exitLog]

end Quic.OnStreamWrite.RISCV64
