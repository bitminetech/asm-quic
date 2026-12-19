import Proofs.QuicTPReadARM64TokenStage
import Proofs.QuicTPReadTokenByte

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

theorem tokenCost {α : Type} (charge : α → Nat) (log : List (Observation α))
    (b : Buffers) (p : Profile) (x : Address) (size : Nat) (bd : cost charge log ≤ 315) :
    cost charge (log ++ (tokenStageLog p b x).map Observation.step ++
      (resumeLoopLog b).map Observation.step) ≤ 240 * (size + 2) := by
  rw [costAppend,costAppend,costSteps,costSteps]
  have n : (tokenStageLog p b x).length = 4 := rfl
  have k : (resumeLoopLog b).length = 2 := rfl
  omega

theorem tokenField {d : Invocation os} {load : Load os.profile} {w y ys : Wire} {q' : Pending}
    (e : Loaded l a) (f : Loaded load d) (z : DecoderGrant a) (z' : DecoderGrant d)
    (rest : Children Arm64.State) (layout : a.b = d.b)
    (ctx : PublicContext (peerContext a) (peerContext d))
    (left : LoopAt a s 92 cur wire q) (right : LoopAt d t 92 cur y q')
    (start : erase q = erase q') (pub : PublicWire (peerContext a) (peerContext d) wire y)
    (ok : field wire = some (2,v,xs)) (ok' : field y = some (2,w,ys))
    (sz : v.length = w.length)
    (fresh : 2 ∉ q.seen) :
    ∃ log : List (Observation (Sum (List Quic.Vget.TraceEvent) (Sum CIDTrace rest.Log))), ∃ u u',
      Route engine os.profile a.b (decodedChildren a (cidChildren a rest)) log s u ∧
      Route engine os.profile d.b (decodedChildren d (cidChildren d rest)) log t u' ∧
      AfterField a u xs (accept (peerContext a) q 2 v) ∧
      AfterField d u' ys (accept (peerContext d) q' 2 w) ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge (cidCharge charge)) log ≤ 240 * (v.length + 2) := by
  have fresh' : 2 ∉ q'.seen := by rw [← erased_seen start];exact fresh
  obtain ⟨_,_,paired,_,_,tail⟩ := matchingValue pub ok
  rw [ok'] at paired
  cases paired
  have leftResult := tokenGuard e z (cidChildren a rest) left ok fresh
  have rightResult := tokenGuard f z' (cidChildren d rest) right ok' fresh'
  have joined : tokenGuardLog (cidChildren a rest).Log os.profile a.b cur wire (peerContext a) =
      tokenGuardLog (cidChildren d rest).Log os.profile d.b cur y (peerContext d) := by
    rw [tokenGuardLog_public _ os.profile a.b cur ctx pub ok,layout]
    rfl
  simp only [← joined] at rightResult
  rw [tokenDecision _ _ _ fresh,tokenDecision _ _ _ fresh']
  by_cases valid : (peerContext a).server = false ∧ v.length = 16
  · have valid' : (peerContext d).server = false ∧ w.length = 16 := by rw [← ctx.server,← sz];exact valid
    simp only [if_pos valid] at leftResult
    simp only [if_pos valid'] at rightResult
    obtain ⟨u,first,body,path,checked,span,budget⟩ := leftResult
    obtain ⟨u',first',body',path',checked',span',_⟩ := rightResult
    rw [if_pos valid,if_pos valid']
    obtain ⟨y₁,r₁,done,last⟩ := tokenStage e (decodedChildren a (cidChildren a rest))
      checked.1 checked.2 span.payload fresh valid.2
    obtain ⟨y₂,r₂,done',last'⟩ := tokenStage f (decodedChildren d (cidChildren d rest))
      checked'.1 checked'.2 span'.payload fresh' valid'.2
    obtain ⟨out,r₃,after⟩ := resumeLoop e (decodedChildren a (cidChildren a rest)) done last span.remaining
    obtain ⟨out',r₄,after'⟩ := resumeLoop f (decodedChildren d (cidChildren d rest)) done' last' span'.remaining
    have same : first = first' := by
      have sameEnd : cursorAt a.b xs = cursorAt d.b ys := by rw [cursorAt,cursorAt,layout,tail.size]
      have len := span.payload.size
      rw [sameEnd,sz] at len
      apply BitVec.eq_of_toNat_eq
      exact Nat.add_right_cancel (len.trans span'.payload.size.symm)
    have eq : tokenStageLog os.profile d.b first' = tokenStageLog os.profile a.b first := by rw [same,layout]
    have eq' : resumeLoopLog d.b = resumeLoopLog a.b := by rw [layout]
    rw [eq] at r₂
    rw [eq'] at r₄
    refine ⟨_,_,_,(path.append r₁).append r₃,(path'.append r₂).append r₄,after,after',?_⟩
    intro charge
    exact tokenCost (decoderCharge (cidCharge charge)) _ a.b os.profile first v.length
      (budget (cidCharge charge))
  · have bad : ¬ ((peerContext d).server = false ∧ w.length = 16) := by rw [← ctx.server,← sz];exact valid
    simp only [if_neg valid] at leftResult
    simp only [if_neg bad] at rightResult
    obtain ⟨u,_,_,path,checked,_,budget⟩ := leftResult
    obtain ⟨u',_,_,path',checked',_,_⟩ := rightResult
    rw [if_neg valid,if_neg bad]
    refine ⟨_,_,_,path,path',checked,checked',?_⟩
    intro charge
    exact Nat.le_trans (budget (cidCharge charge)) (by omega)

end Quic.TPRead.ARM64
