import Proofs.QuicCertExtsARM64Three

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

def nonhostLog (b : Buffers) (os : OS) (d : Target) (xs : Key) (critical : Bool) :=
  if critical = false then (optionalLog b).map Observation.step else
    let both := (optionalLog b ++ standardLengthLog b).map Observation.step
    if d.width ≠ 3 then both else both ++ threeLog b os d xs

theorem nonhostBound (b : Buffers) (os : OS) (d : Target) (xs : Key) (critical : Bool) :
    cost (nonhostLog b os d xs critical) ≤ 60 := by
  have a : (optionalLog b).length ≤ 2 := by exact (show 1 ≤ 2 by decide)
  have h : (standardLengthLog b).length = 2 := rfl
  have := threeBound b os d xs
  unfold nonhostLog
  split
  · rw [cost_steps];omega
  · dsimp only
    split <;> simp only [cost_append,cost_steps,List.length_append] <;> omega

theorem nonhost (e : Loaded load a) (c : Posted a s 632 d i start critical)
    {xs : Key} (data : Series a.b (original a) d.pos xs) (len : xs.length = d.width)
    (lim : d.width ≤ 2048) {r : Result} (acc : Accumulator os.profile a.b (bytes s.mem) r) :
    ∃ t, Route engine os.profile a.b (children os a.callee) (nonhostLog a.b os d xs critical) s t ∧
      BelowTable os.profile a.b (bytes s.mem) (bytes t.mem) ∧ Accumulator os.profile a.b (bytes t.mem) r ∧
      ForPolicy a t (decisionPC (!critical || ExtUnderstood.understood xs)) d i := by
  obtain ⟨u,path,eq,p⟩ := optional e c
  unfold nonhostLog
  cases critical
  · rw [if_pos rfl] at p ⊢
    refine ⟨u,.block path (optionalScope e),?_,?_,p.ready,p.limit⟩
    · rw [eq];exact ChangedWithin.refl _ _ _
    · rw [eq];exact acc
  · rw [if_neg (by decide)] at p ⊢
    obtain ⟨v,step,m,q⟩ := standardLength e p lim
    have head := Route.block (c := children os a.callee) (path.append step)
      ((optionalScope e).append (standardLengthScope e))
    dsimp only
    by_cases size : d.width ≠ 3
    · have no : ExtUnderstood.understood xs = false := by
        unfold ExtUnderstood.understood
        split
        · simp at len;omega
        · rfl
      rw [if_pos size] at q ⊢
      rw [no]
      refine ⟨v,head,?_,?_,q.ready,q.limit⟩
      · rw [m,eq];exact ChangedWithin.refl _ _ _
      · rw [m,eq];exact acc
    · rw [if_neg size] at q ⊢
      have fits : d.width = 3 := by omega
      have save := acc
      rw [←eq,←m] at save
      obtain ⟨t,last,change,ac,post⟩ := three e q fits data (len.trans fits) save
      rw [m,eq] at change
      exact ⟨t,head.append last,change,ac,post⟩

end Quic.CertExts.ARM64
