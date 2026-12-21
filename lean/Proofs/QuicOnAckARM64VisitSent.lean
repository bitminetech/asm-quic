import Proofs.QuicOnAckARM64Remove
import Proofs.QuicOnAckARM64GetSlot
import Proofs.QuicOnAckRound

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

def visitSentLog (α : Type) (a : Invocation os) (q : Request) (rs : List Range)
    (ring : Ring) (i : Nat) (row : Receipt) (top : Address) (log : Option RecordGone.ARM64.History) :=
  retireSlotLog (Sum RecordGone.ARM64.History α) a ++
    ((inspectLog os.profile a.b (slotPtr a.b ring i) row q rs top).map Observation.step ++
      (match log with | none => [] | some c => removeLog α a c))

def SeenSent (a : Invocation os) (r : Ring) (i : Nat) (row : Receipt) (u : Bytes) :
    Option RecordGone.ARM64.History → Prop
  | none => True
  | some c => GoneShown os a.b (r.slot i) (markSlot a.b r i row u) c

theorem visitSent (e : Loaded l a) (img : RecordImage a) (code : GoneImage a)
    (y : GoneEnv a) (rest : Children Arm64.State)
    (h : Indexed a q k m u z (BitVec.ofNat 64 i) s 324)
    (ready : ReadySlot a.b q rs ring count i row u) (ranges : Ranges a.b q u 0 rs)
    (fit : 16 ≤ a.b.rangeExtent) :
    ∃ log w t, Route engine os.profile a.b (spaceChildren a (recordChildren a (goneChildren y rest)))
      (visitSentLog rest.Log a q rs ring i row (largest a.b u) log) s t ∧
      Indexed a q k m w (reportSent q rs (largest a.b u) z row) (BitVec.ofNat 64 (i+1)) t 324 ∧
      Visit a.b q rs ring i row u w ∧ Called RecordGone.ARM64.History.count a.b q rs row log ∧
      SeenSent a ring i row u log := by
  obtain ⟨s₁,first,next,ptr⟩ := retireSlot e img (goneChildren y rest) h ready.view ready.index
  obtain ⟨s₂,test,after⟩ := inspectRecord e next ptr ready.data ranges fit
  have scope := inspectScope e ready.data ranges fit (largest a.b u)
  by_cases yes : row.newly q.space rs
  · rw [if_pos yes] at after
    obtain ⟨supply⟩ := ready.grant yes
    have valid := prepareRetirement e.geometry ready.node ready.view ready.index ready.data (ready.live yes)
    obtain ⟨log,w,t,path,done,⟨out,mem⟩,effect,shown,limit⟩ :=
      remove e code y rest valid supply after.1 after.2
    refine ⟨some log,w,t,.append first (.append (.block test scope) path),?_,?_,?_,shown⟩
    · rw [reportSent,if_pos yes];exact done
    · rw [Visit,if_pos yes]
      exact ⟨out,mem,effect⟩
    · rw [Called,if_pos yes];exact ⟨log,rfl,limit⟩
  rw [if_neg yes] at after
  refine ⟨none,u,s₂,?_,?_,?_,?_,trivial⟩
  · unfold visitSentLog
    simp only [List.append_nil]
    exact .append first (.block test scope)
  · rw [reportSent,if_neg yes];exact after
  · rw [Visit,if_neg yes]
  · rw [Called,if_neg yes]

end Quic.OnAck.ARM64
