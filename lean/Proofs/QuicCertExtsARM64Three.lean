import Proofs.QuicCertExtsARM64PolicyGate

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



variable {d : Target} {i start : Nat} {critical : Bool}
variable {x y z : UInt8}

def decisionPC (ok : Bool) := if ok then 704 else 728

def threeLog (b : Buffers) (os : OS) (d : Target) (xs : Key) :=
  (takeThreeLog b d).map Observation.step ++ consultLog b os xs ++
    (statusPolicyLog b ++ answerPolicyLog b os).map Observation.step

theorem threeBound (b : Buffers) (os : OS) (d : Target) (xs : Key) :
    cost (threeLog b os d xs) ≤ 56 := by
  rw [threeLog,cost_append,cost_append,cost_steps,cost_steps]
  have front : (takeThreeLog b d).length = 4 := rfl
  have back : (statusPolicyLog b ++ answerPolicyLog b os).length ≤ 4 := by
    exact (show 3 ≤ 4 from by decide)
  have := consultBound b os xs
  omega

theorem three (e : Loaded load a) (c : Posted a s 644 d i start critical)
    (size : d.width = 3) {xs : Key} (data : Series a.b (original a) d.pos xs) (len : xs.length = 3)
    {r : Result} (acc : Accumulator os.profile a.b (bytes s.mem) r) :
    ∃ t, Route engine os.profile a.b (children os a.callee) (threeLog a.b os d xs) s t ∧
      BelowTable os.profile a.b (bytes s.mem) (bytes t.mem) ∧ Accumulator os.profile a.b (bytes t.mem) r ∧
      ForPolicy a t (decisionPC (ExtUnderstood.understood xs)) d i := by
  obtain ⟨x,y,z,rfl⟩ : ∃ x y z, xs = [x,y,z] := by
    match xs with
    | [x,y,z] => exact ⟨x,y,z,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
  obtain ⟨u,path,eq,triple⟩ := takeThree e c size data
  have saved := acc
  rw [←eq] at saved
  obtain ⟨v,child,change,ac,ready,status,ans⟩ := consult e triple saved
  obtain ⟨w,gate,m,h⟩ := statusPolicy e ready status
  rw [←m] at ans
  obtain ⟨t,branch,mt,post⟩ := answerPolicy e h ans
  have pc : (if (ExtUnderstood.reference [x,y,z]).2 = 0 then 728 else 704) =
      decisionPC (ExtUnderstood.understood [x,y,z]) := by
    unfold ExtUnderstood.reference decisionPC
    cases ExtUnderstood.understood [x,y,z] <;> rfl
  rw [pc] at post
  have fit := data.within.fits
  rw [len] at fit
  refine ⟨t,.append (.append (.block path (takeThreeScope e fit)) child)
    (.block (gate.append branch) ((statusPolicyScope e).append (answerPolicyScope e))),?_,?_,post⟩
  · rw [mt,m,←eq];exact change
  · rw [mt,m];exact ac

end Quic.CertExts.ARM64
