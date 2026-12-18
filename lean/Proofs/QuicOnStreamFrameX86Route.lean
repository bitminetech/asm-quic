import Proofs.QuicOnStreamFrameAnswers
import Proofs.QuicOnStreamFrameX86Scope

namespace Quic.OnStreamFrame.X86_64

open X86
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


def changes (a : Invocation os) (o : Owned a.input) (ms : List SegmentAdd.Move) :=
  (packLog a.b).map Observation.step ++ (segmentCallLog a.b).map Observation.step ++
    [.segment (segmentTrace os a.b (segmentInput o).request ms)] ++ (jumpLog a.b).map Observation.step

def payload (a : Invocation os) (o : Owned a.input) (ms : List SegmentAdd.Move) :=
  (clipLog a.b (location a.input 312)
    (decide (a.input.size.offset < Registered.start a.input))).map Observation.step ++
    if a.input.size.stop ≤ Registered.start a.input then [] else changes a o ms

def validation (a : Invocation os) (o : Owned a.input) (ms : List SegmentAdd.Move) :=
  (prepareLog os a.b).map Observation.step ++ [.limits (creditTrace a)] ++
    (decisionLog a.b).map Observation.step ++
    if creditError a.input = 0#64 then payload a o ms else []

def branch (a : Invocation os) (o : Owned a.input) (ms : List SegmentAdd.Move) :=
  (checkLog a.b).map Observation.step ++
    if (resolved a.input).offset = 0 then [] else
      (guardLog a.b (location a.input 48)).map Observation.step ++
        if already a.input then [] else validation a o ms

def Affordable (a : Invocation os) (o : Owned a.input) (ms : List SegmentAdd.Move) :=
  Active a.input → Inserts o →
    SegmentAdd.Registered.cost (segmentTrace os a.b (segmentInput o).request ms) ≤
      SegmentAdd.Registered.fuel (segmentInput o)

theorem Resolved.copy (h : Resolved a s) (eq : bytes t.mem = bytes s.mem) : Resolved a t := by
  constructor <;> rw [eq]
  · exact h.arena
  · exact h.code
  · exact h.offset

theorem handle (e : Loaded load a) (lease : SegmentLease a) (limits : LimitLease a)
    (o : Owned a.input) (c : Resumed a s) (h : Resolved a s)
    (small : a.input.size.stop < StreamRead.streamLimit)
    {ms : List SegmentAdd.Move} (plan : Scheduled o ms) :
    ∃ t, Route engine os.profile a.b (children a) (branch a o ms) s t ∧
      Affordable a o ms ∧ Exiting a t ∧ Published o (bytes t.mem) := by
  obtain ⟨u,path,r,mem⟩ := test e c h
  have res := h.copy (t := u) mem
  have check := Route.block (c := children a) path (checkLogScope e)
  unfold destination at r
  by_cases z : (resolved a.input).offset = 0
  · rw [if_pos z] at r
    have off : ¬checkSize (resolved a.input) := fun h => h.1 z
    refine ⟨u,?_,fun ok => False.elim (off ok.1),⟨r.base,r.pc⟩,
      bypassed o small off res.arena res.code res.offset⟩
    rw [branch,if_pos z,List.append_nil]
    exact check
  rw [if_neg z] at r
  obtain ⟨v,guarded,k,bytesEq⟩ := guard e res r z
  have data := res.copy (t := v) bytesEq
  have gate := Route.block (c := children a) guarded (guardLogScope e z)
  unfold afterGuard at k
  by_cases bit : already a.input = true
  · rw [if_pos bit] at k
    have off : ¬checkSize (resolved a.input) := fun h => Bool.noConfusion (bit.symm.trans h.2)
    refine ⟨v,?_,fun ok => False.elim (off ok.1),⟨k.base,k.pc⟩,
      bypassed o small off data.arena data.code data.offset⟩
    rw [branch,if_neg z,if_pos bit,List.append_nil]
    exact check.append gate
  rw [if_neg bit] at k
  have active : checkSize (resolved a.input) := ⟨z,show already a.input = false by simpa using bit⟩
  obtain ⟨w,setup,ready⟩ := prepare e k
  obtain ⟨y,call,limited⟩ := limitChild e limits ready z data.arena
  obtain ⟨result,checked⟩ := assessed e ready z data.arena data.offset limited
  obtain ⟨t,judge,p,equal⟩ := decision e result checked
  have trace := ((Route.block setup (prepareScope e)).append call).append
    (Route.block judge (decisionLogScope e))
  have seen : CheckedLimits a.input (bytes t.mem) := by rw [equal]; exact checked

  unfold afterCredit at p
  by_cases zero : creditError a.input = 0#64
  · rw [if_pos zero] at p
    have accepted : Active a.input := ⟨active,(creditOK a.input).mp zero⟩
    obtain ⟨x,clipped,q,same⟩ := clip e p z small zero seen
    have partialPath := Route.block (c := children a) clipped (clipLogScope e z _)
    have fresh : CheckedLimits a.input (bytes x.mem) := by rw [same]; exact seen
    unfold afterClip at q
    by_cases empty : a.input.size.stop ≤ Registered.start a.input
    · rw [if_pos empty] at q
      have miss : ¬ Inserts o := Nat.not_lt.mpr empty
      refine ⟨x,?_,fun _ take => (miss take).elim,⟨q.base,q.pc⟩,noData o small accepted empty fresh⟩
      rw [branch,if_neg z,if_neg bit,validation,if_pos zero,payload,if_pos empty,List.append_nil]
      exact check.append (gate.append (trace.append partialPath))
    rw [if_neg empty] at q
    have take : Inserts o := Nat.lt_of_not_ge empty
    have endWord : wordAt (bytes x.mem) (arg a.b os.profile 16) = stop a.input := by
      rw [same,equal]; exact stagedEnd e ready z data.arena limited
    obtain ⟨b,request,packed⟩ := pack e q fresh.offset endWord
    obtain ⟨i,jump,entry⟩ := segmentCall e packed
    obtain ⟨last,route,d,kept⟩ := insertRun e lease o entry z small zero take fresh (plan small accepted take)
    obtain ⟨base,pc,err,slot⟩ := insertedBack e entry d kept
    obtain ⟨out,back,exit,unchanged⟩ := afterInsert e base pc
    refine ⟨out,?_,fun _ _ => d.bound,exit,?_⟩
    · rw [branch,if_neg z,if_neg bit,validation,if_pos zero,payload,if_neg empty,changes]
      exact check.append (gate.append (trace.append (partialPath.append
        ((((Route.block request (packLogScope e)).append
          (Route.block jump (segmentCallLogScope e))).append route).append
          (Route.block back (jumpLogScope e))))))
    · rw [unchanged]
      exact inserted o small accepted take d.result.state err slot
  rw [if_neg zero] at p
  refine ⟨t,?_,fun ok => False.elim (zero ((creditOK a.input).mpr ok.2)),
    ⟨p.base,p.pc⟩,declined o small active zero seen⟩
  rw [branch,if_neg z,if_neg bit,validation,if_neg zero,List.append_nil]
  exact check.append (gate.append trace)

end Quic.OnStreamFrame.X86_64
