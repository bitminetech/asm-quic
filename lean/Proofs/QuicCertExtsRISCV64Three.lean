import Proofs.QuicCertExtsRISCV64PolicyGate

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
variable {x y z : UInt8}

def decisionPC (ok : Bool) := if ok then 548 else 562

def threeLog (b : Buffers)  (d : Target) (xs : Key) :=
  (takeThreeLog b d).map Observation.step ++ consultLog b xs ++
    (statusPolicyLog b ++ answerPolicyLog b).map Observation.step

theorem threeBound (b : Buffers)  (d : Target) (xs : Key) :
    cost (threeLog b d xs) ≤ 56 := by
  rw [threeLog,cost_append,cost_append,cost_steps,cost_steps]
  have front : (takeThreeLog b d).length = 4 := rfl
  have back : (statusPolicyLog b ++ answerPolicyLog b).length ≤ 4 := by
    exact (show 3 ≤ 4 from by decide)
  have := consultBound b xs
  omega

theorem three (e : Loaded load a) (c : Posted a s 500 d i start critical)
    (size : d.width = 3) {xs : Key} (data : Series a.b (original a) d.pos xs) (len : xs.length = 3)
    {r : Result} (acc : Accumulator .linuxRV a.b (bytes a s) r) :
    ∃ t, Route engine .linuxRV a.b (children a.callee) (threeLog a.b d xs) s t ∧
      BelowTable .linuxRV a.b (bytes a s) (bytes a t) ∧ Accumulator .linuxRV a.b (bytes a t) r ∧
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
  have pc : (if (ExtUnderstood.reference [x,y,z]).2 = 0 then 562 else 548) =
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

end Quic.CertExts.RISCV64
