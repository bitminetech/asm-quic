import Proofs.QuicOnAckRISCV64ApplyGrowth
import Proofs.QuicOnAckGrowthRound

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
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

variable {slots : List (Nat × Address)} {row : Receipt} {n : Address}


variable {q : Request} {k : SpaceID} {u : Bytes} {z : Evidence} {v : Address}
variable {origin : RAMMachine}

open Quic.DetectLoss.Registered (Ring)
variable {ring : Ring} {count i : Nat}

def visitGrowthLog (α : Type) (a : Invocation) (ring : Ring) (i : Nat)
    (log : Option GrowthLog) : GrowthTrace α :=
  growthSlotLog (Sum RecordGone.RISCV64.History (Sum SampleLog (Sum DetectLog (Sum GrowthLog α)))) a ++
    ((growthFlagLog a.b (slotPtr a.b ring i)).map Observation.step ++
      (match log with | none => [] | some c => applyGrowthLog α a (slotPtr a.b ring i) c))

def GrowthSeen (a : Invocation) : Option GrowthInput → Option GrowthLog → Prop
  | none, none => True
  | some w, some c => GrowthShown a.b w c ∧ c.length ≤ 803
  | _, _ => False

theorem GrowthSeen.equal {w : Option GrowthInput} {es fs : Option GrowthLog}
    (left : GrowthSeen a w es) (right : GrowthSeen a w fs) : es = fs := by
  cases w <;> cases es <;> cases fs <;> simp only [GrowthSeen] at *
  all_goals first | contradiction | rfl | exact congrArg some (GrowthShown.equal left.1 right.1)

theorem visitGrowth (e : Loaded l a) (img : RecordImage a) (code : GrowthImage a) (y : GoneEnv a) (env : DetectEnv a)
    (rest : Children RAMMachine)
    (h : Indexed (origin := origin) l a q k m u z (BitVec.ofNat 64 i) s 544)
    (view : RingView a.b u ring count) (ok : i < count) :
    ∃ log nextOrigin t, Route engine .linuxRV a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env (growthChildren a rest))))))
      (visitGrowthLog rest.Log a ring i log) s t ∧
      Indexed (origin := nextOrigin) l a q k m (growOne a.b (snapshot a.b m) ring i u) z (BitVec.ofNat 64 (i+1)) t 544 ∧
      GrowthSeen a (growthChoice a.b (snapshot a.b m) ring i u) log := by
  have data := view.current e.geometry ok
  obtain ⟨s₁,first,next,ptr⟩ := growthSlot e img (goneChildren y (sampleChildren a (detectChildren env (growthChildren a rest)))) h view ok
  obtain ⟨s₂,test,after,ptr',info,mask⟩ := growthFlag e next ptr data
  have scope := growthFlagScope e data
  by_cases no : (packetRow u (slotPtr a.b ring i)).info &&& 134217728 = 0
  · rw [if_pos no] at after
    refine ⟨none,origin,s₂,?_,?_,?_⟩
    · unfold visitGrowthLog
      simp only [List.append_nil]
      exact .append first (.block test scope)
    · simpa only [growOne,no,if_true] using after
    · simp only [growthChoice,no,if_true,GrowthSeen]
  rw [if_neg no] at after
  obtain ⟨log,w,t,path,done,shown,bound⟩ :=
    applyGrowth e code y env rest after ptr' info mask data
  refine ⟨some log,w,t,.append first (.append (.block test scope) path),?_,?_⟩
  · simpa only [growOne,if_neg no] using done
  · simp only [growthChoice,if_neg no,GrowthSeen]
    exact ⟨shown,bound⟩

end Quic.OnAck.RISCV64
