import Proofs.QuicFramesOutARM64CryptoRoom
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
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

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


variable {ring : Load os.profile}

def checkCryptoLog (α : Type) (p : Profile) (b : Buffers) (ring : Load p) (q : Quic.FramesOut.State) :
    List (Observation (Sum MayElicit.Contract.Observations α)) :=
  (cryptoTestLog b).map Observation.step ++
    if b.cryptoSize ≤ q.sent.toNat then [] else
      admissionLog α p b ring .crypto ++
        if cryptoAllowed q then (cryptoRoomLog b).map Observation.step else []

theorem checkCryptoEqual {q' : Quic.FramesOut.State} (same : Same q q')
    (α : Type) (p : Profile) (b : Buffers) (ring : Load p) :
    checkCryptoLog α p b ring q = checkCryptoLog α p b ring q' := by
  unfold checkCryptoLog cryptoAllowed
  rw [same.sent,same.app.gate]

def BudgetReg (b : Buffers) (s : Arm64.State) (q : Quic.FramesOut.State) :=
  reg s 11 = payloadRoom b q

theorem checkCrypto (e : Loaded l a) (z : GateImage a ring) (rest : Children Arm64.State)
    (h : Live a s 564 q) (fixed : FixedGate a.b q.app.gate) :
    let log := checkCryptoLog rest.Log os.profile a.b ring q
    ∃ t, Route engine os.profile a.b (gateChildren a ring rest) log s t ∧
      (if emitCrypto a.b q then Live a t 632 q ∧ BudgetReg a.b t q else Live a t 952 q) ∧
      ∀ charge, cost (gateCharge charge) log ≤ 68 := by
  obtain ⟨u,path,atGate⟩ := cryptoTest e h
  have route : Route engine os.profile a.b (gateChildren a ring rest)
      ((cryptoTestLog a.b).map Observation.step) s u := .block path (cryptoTestScope e)
  have len : (cryptoTestLog a.b).length ≤ 4 := Nat.le_of_ble_eq_true rfl
  dsimp only
  unfold checkCryptoLog emitCrypto
  by_cases empty : a.b.cryptoSize ≤ q.sent.toNat
  · simp only [if_pos empty,decide_eq_false (Nat.not_lt.mpr empty),Bool.false_and,
      Bool.false_eq_true,if_false,List.append_nil] at atGate ⊢
    refine ⟨u,route,atGate,fun charge => ?_⟩
    rw [costSteps]
    omega
  simp only [if_neg empty,decide_eq_true (Nat.lt_of_not_ge empty),Bool.true_and] at atGate ⊢
  obtain ⟨v,call,afterGate,limit⟩ := checkAdmission e z rest .crypto atGate fixed
  change Live a v (if cryptoAllowed q then 620 else 952) q at afterGate
  cases go : cryptoAllowed q <;> rw [go] at afterGate
  · simp only [Bool.false_eq_true,if_false,List.append_nil,Bool.false_and] at afterGate ⊢
    refine ⟨v,.append route call,afterGate,fun charge => ?_⟩
    rw [costAppend,costSteps]
    have := limit charge
    omega
  simp only [if_true,Bool.true_and] at afterGate ⊢
  have fit : a.b.start + q.app.wire.length ≤ 1184 := by
    obtain ⟨_,_,_,dv⟩ := afterGate
    exact dv.room
  obtain ⟨t,last,mem,remaining,next⟩ := cryptoRoom e afterGate.1 fit
  refine ⟨t,.append route (.append call (.block last (cryptoRoomScope e))),?_,fun charge => ?_⟩
  · change Active a t (if free a.b q ≤ 11 then 952 else 632) q.app.wire.length at next
    by_cases short : free a.b q ≤ 11
    · rw [if_pos short] at next
      rw [decide_eq_false (Nat.not_lt.mpr short),if_neg (by decide)]
      exact afterGate.advance mem next
    · rw [if_neg short] at next
      rw [decide_eq_true (Nat.lt_of_not_ge short),if_pos rfl]
      exact ⟨afterGate.advance mem next,remaining⟩
  · rw [costAppend,costAppend,costSteps,costSteps]
    have := limit charge
    have tail : (cryptoRoomLog a.b).length ≤ 4 := Nat.le_of_ble_eq_true rfl
    omega

end Quic.FramesOut.ARM64
