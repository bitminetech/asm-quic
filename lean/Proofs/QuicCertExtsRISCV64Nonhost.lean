import Proofs.QuicCertExtsRISCV64Three

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}



variable {d : Target} {i start : Nat} {critical : Bool}

def nonhostLog (b : Buffers)  (d : Target) (xs : Key) (critical : Bool) :=
  if critical = false then (optionalLog b).map Observation.step else
    let both := (optionalLog b ++ standardLengthLog b).map Observation.step
    if d.width ≠ 3 then both else both ++ threeLog b d xs

theorem nonhostBound (b : Buffers)  (d : Target) (xs : Key) (critical : Bool) :
    cost (nonhostLog b d xs critical) ≤ 60 := by
  have a : (optionalLog b).length ≤ 2 := by exact (show 1 ≤ 2 by decide)
  have h : (standardLengthLog b).length = 2 := rfl
  have := threeBound b d xs
  unfold nonhostLog
  split
  · rw [cost_steps];omega
  · dsimp only
    split <;> simp only [cost_append,cost_steps,List.length_append] <;> omega

theorem nonhost (e : Loaded load a) (c : Posted a s 490 d i start critical)
    {xs : Key} (data : Series a.b (original a) d.pos xs) (len : xs.length = d.width)
    (lim : d.width ≤ 2048) {r : Result} (acc : Accumulator .linuxRV a.b (bytes a s) r) :
    ∃ t, Route engine .linuxRV a.b (children a.callee) (nonhostLog a.b d xs critical) s t ∧
      BelowTable .linuxRV a.b (bytes a s) (bytes a t) ∧ Accumulator .linuxRV a.b (bytes a t) r ∧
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
    have head := Route.block (c := children a.callee) (path.append step)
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

end Quic.CertExts.RISCV64
