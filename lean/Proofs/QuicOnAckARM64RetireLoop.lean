import Proofs.QuicOnAckARM64SentTrace
import Proofs.QuicOnAckScanFacts

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {n : Address}

open Quic.DetectLoss.Registered (Ring)

variable {ring : Ring} {count i : Nat} {row : Receipt} {rs : List Range}

variable {α : Type} {rows : List Receipt} {top : Address}

variable {initial : Bytes}

theorem retireLoop (e : Loaded l a) (img : RecordImage a) (code : GoneImage a)
    (y : GoneEnv a) (rest : Children Arm64.State) (facts : ScanFacts a.b q rs ring rows initial)
    (fit : 16 ≤ a.b.rangeExtent)
    (todo : List Receipt) (tail : rows.drop i = todo) (size : i + todo.length = rows.length)
    (prior : Retiring a.b q rs ring rows initial i u) (ranges : Ranges a.b q u 0 rs)
    (h : Indexed a q k m u z (BitVec.ofNat 64 i) s 324) :
    ∃ es w t, Route engine os.profile a.b (spaceChildren a (recordChildren a (goneChildren y rest))) es s t ∧
      SentTrace rest.Log a q rs ring rows initial (largest a.b u) i todo es ∧
      Retiring a.b q rs ring rows initial rows.length w ∧
      Ranges a.b q w 0 rs ∧ largest a.b w = largest a.b u ∧
      Sweep a q k m w (todo.foldl (reportSent q rs (largest a.b u)) z) t 536 := by
  induction todo generalizing i u z s with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at size
    subst i
    obtain ⟨t,guard,exit⟩ := retireStop e h (facts.final prior)
    exact ⟨_,u,t,.block guard (retireGuardScope e),.stop,prior,ranges,rfl,exit⟩
  | cons row todo ih =>
    obtain ⟨idx,tail'⟩ := remaining tail
    have ready := facts.slot prior idx
    obtain ⟨log,w,t,path,next,eff,called,shown⟩ := visitSent e img code y rest h ready ranges fit
    obtain ⟨kept,eq⟩ := eff.pairs e.geometry ready.data ranges fit
    have restSize : i+1+todo.length = rows.length := by rw [List.length_cons] at size;omega
    obtain ⟨es,v,r,run,trace,done,fixed,top',exit⟩ :=
      ih tail' restSize (.step prior idx eff) kept next
    rw [eq] at trace exit
    exact ⟨_,v,r,path.append run,.step prior idx called shown trace,done,fixed,top'.trans eq,exit⟩

theorem retireAll (e : Loaded l a) (img : RecordImage a) (code : GoneImage a)
    (y : GoneEnv a) (rest : Children Arm64.State) (facts : ScanFacts a.b q rs ring rows u)
    (fit : 16 ≤ a.b.rangeExtent) (ranges : Ranges a.b q u 0 rs)
    (h : Sweep a q k m u z s 320) :
    ∃ es w t, Route engine os.profile a.b (spaceChildren a (recordChildren a (goneChildren y rest)))
      ((retireInitLog a.b).map Observation.step ++ es) s t ∧
      SentTrace rest.Log a q rs ring rows u (largest a.b u) 0 rows es ∧
      Retiring a.b q rs ring rows u rows.length w ∧
      Ranges a.b q w 0 rs ∧ largest a.b w = largest a.b u ∧
      Sweep a q k m w (rows.foldl (reportSent q rs (largest a.b u)) z) t 536 := by
  obtain ⟨s₁,path,first⟩ := retireInit e h
  obtain ⟨es,w,t,run,result⟩ := retireLoop e img code y rest facts fit rows List.drop_zero
    (Nat.zero_add _) .start ranges first
  exact ⟨es,w,t,.append (.block path (retireInitScope e)) run,result⟩

end Quic.OnAck.ARM64
