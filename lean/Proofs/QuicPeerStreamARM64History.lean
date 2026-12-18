import Proofs.QuicPeerStreamARM64Body
import Proofs.QuicPeerStreamVacancies

namespace Quic.PeerStream.ARM64

open Arm64
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {d : Invocation os}

def history (a : Invocation os) :=
  bodyEvents a ++ (publishLog a.b ++ exitLog a.b).map Observation.step

theorem loop_public (pub : Public a.input d.input) (path : Plan) :
    loopEvents a path = loopEvents d path := by
  induction path with
  | exhausted =>
    simp only [loopEvents,trial,createTrace,pub.buffers,pub.layout]
  | last off =>
    simp only [loopEvents,trial,createTrace,successSteps,bumpLog,lastSlotLog,connPtr,pub.buffers,pub.layout]
  | more off next ih =>
    simp only [loopEvents,trial,createTrace,successSteps,bumpLog,connPtr,pub.buffers,pub.layout,ih]

theorem missing_public (pub : Public a.input d.input) : missingEvents a = missingEvents d := by
  have ord : ordinal a.input = ordinal d.input := by unfold ordinal; rw [pub.query]
  have bit : initiator a.input = initiator d.input := by unfold initiator; rw [pub.query]
  have same : openEvents a = openEvents d := by
    have peer := pub.param_eq 2160 (by decide)
    unfold openEvents
    by_cases h : ordinal a.input < param a.input 2160
    · rw [if_pos h,← peer,← ord,if_pos h]
      simp only [openCheckLog,connPtr,pub.buffers,pub.layout]
    · rw [if_neg h,← peer,← ord,if_neg h,pub.attempts_eq (Nat.le_of_not_lt h),loop_public pub]
      simp only [openCheckLog,connPtr,pub.buffers,pub.layout]
  simp only [missingEvents,roleLog,ord,bit,pub.param_eq 16 (by decide),peerEvents,
    limitCheckLog,pub.param_eq 2168 (by decide),same,localEvents,localCheckLog,
    pub.param_eq 2152 (by decide),connPtr,pub.buffers,pub.layout]

theorem history_public (pub : Public a.input d.input) : history a = history d := by
  have key : searchKey a = searchKey d := by
    unfold searchKey lookupKey
    have same : slots a.input.layout (view (original a) a.b.state) a.input.members =
        slots d.input.layout (view (original d) d.b.state) d.input.members := pub.list
    rw [same,pub.layout,pub.query,pub.buffers]
  simp only [history,bodyEvents,enterEvents,searchEvents,lookupEvents,pub.found_eq,key,
    missing_public pub,pub.buffers,pub.query]

theorem finished (e : Loaded load a) (lease : LookupLease a) (grant : CreateLease a) :
    ∃ t m, Route engine os.profile a.b (children a) (history a) a.initial t ∧
      cost (history a) ≤ loopBudget a.input.layout 0 + 9*a.input.layout.count + 192 ∧
      Done 0 a m t ∧ Agree a.b.extent (view (bytes t.mem) a.b.state) (expected a.input).arena ∧
      wordAt (bytes t.mem) a.b.output = BitVec.ofNat 64 (expected a.input).error ∧
      wordAt (bytes t.mem) (a.b.output+8) = BitVec.ofNat 64 (expected a.input).offset := by
  obtain ⟨u,body,bound,m,h,same⟩ := body_run e lease grant
  obtain ⟨t,finish,done,code,offset⟩ := h.finish e
  refine ⟨t,m,body.append (.block finish ((publishLogScope e).append (exitLogScope e))),
    ?_,done,(done.view.agree e.geometry).trans same,code,offset⟩
  simp only [history,cost_append,cost_steps,List.length_append,publishLog,exitLog,
    List.length_cons,List.length_nil]
  omega

end Quic.PeerStream.ARM64
