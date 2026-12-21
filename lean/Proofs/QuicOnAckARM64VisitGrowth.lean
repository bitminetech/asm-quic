import Proofs.QuicOnAckARM64ApplyGrowth
import Proofs.QuicOnAckGrowthRound

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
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

variable {slots : List (Nat × Address)} {row : Receipt} {n : Address}


variable {q : Request} {k : SpaceID} {u : Bytes} {z : Evidence} {v : Address}

open Quic.DetectLoss.Registered (Ring)
variable {ring : Ring} {count i : Nat}

def visitGrowthLog (α : Type) (a : Invocation os) (ring : Ring) (i : Nat)
    (log : Option GrowthLog) : GrowthTrace α :=
  growthSlotLog (Sum RecordGone.ARM64.History (Sum SampleLog (Sum DetectLog (Sum GrowthLog α)))) a ++
    ((growthFlagLog a.b (slotPtr a.b ring i)).map Observation.step ++
      (match log with | none => [] | some c => applyGrowthLog α a (slotPtr a.b ring i) c))

def GrowthSeen (a : Invocation os) : Option GrowthInput → Option GrowthLog → Prop
  | none, none => True
  | some w, some c => GrowthShown os a.b w c ∧ c.length ≤ 803
  | _, _ => False

theorem GrowthSeen.equal {w : Option GrowthInput} {es fs : Option GrowthLog}
    (left : GrowthSeen a w es) (right : GrowthSeen a w fs) : es = fs := by
  cases w <;> cases es <;> cases fs <;> simp only [GrowthSeen] at *
  all_goals first | contradiction | rfl | exact congrArg some (GrowthShown.equal left.1 right.1)

theorem visitGrowth (e : Loaded l a) (img : RecordImage a) (code : GrowthImage a) (y : GoneEnv a) (env : DetectEnv a)
    (rest : Children Arm64.State)
    (h : Indexed a q k m u z (BitVec.ofNat 64 i) s 644)
    (view : RingView a.b u ring count) (ok : i < count) :
    ∃ log t, Route engine os.profile a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env (growthChildren a rest))))))
      (visitGrowthLog rest.Log a ring i log) s t ∧
      Indexed a q k m (growOne a.b (snapshot a.b m) ring i u) z (BitVec.ofNat 64 (i+1)) t 644 ∧
      GrowthSeen a (growthChoice a.b (snapshot a.b m) ring i u) log := by
  have data := view.current e.geometry ok
  obtain ⟨s₁,first,next,ptr⟩ := growthSlot e img (goneChildren y (sampleChildren a (detectChildren env (growthChildren a rest)))) h view ok
  obtain ⟨s₂,test,after,ptr',info⟩ := growthFlag e next ptr data
  have scope := growthFlagScope e data
  by_cases no : (packetRow u (slotPtr a.b ring i)).info &&& 134217728 = 0
  · rw [if_pos no] at after
    refine ⟨none,s₂,?_,?_,?_⟩
    · unfold visitGrowthLog
      simp only [List.append_nil]
      exact .append first (.block test scope)
    · simpa only [growOne,no,if_true] using after
    · simp only [growthChoice,no,if_true,GrowthSeen]
  rw [if_neg no] at after
  obtain ⟨log,t,path,done,shown,bound⟩ :=
    applyGrowth e code y env rest after ptr' info data
  refine ⟨some log,t,.append first (.append (.block test scope) path),?_,?_⟩
  · simpa only [growOne,if_neg no] using done
  · simp only [growthChoice,if_neg no,GrowthSeen]
    exact ⟨shown,bound⟩

end Quic.OnAck.ARM64
