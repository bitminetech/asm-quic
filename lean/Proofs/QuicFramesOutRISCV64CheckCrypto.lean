import Proofs.QuicFramesOutRISCV64CryptoRoom
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutCryptoPlan

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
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

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

variable {q : Quic.FramesOut.State}


variable {ring : Load .linuxRV}

def checkCryptoLog (α : Type) (b : Buffers) (ring : Load .linuxRV) (q : Quic.FramesOut.State) :
    List (Observation (Sum MayElicit.Contract.Observations α)) :=
  (cryptoTestLog b).map Observation.step ++
    if b.cryptoSize ≤ q.sent.toNat then [] else
      admissionLog α b ring .crypto ++
        if cryptoAllowed q then (cryptoRoomLog b).map Observation.step else []

theorem checkCryptoEqual {q' : Quic.FramesOut.State} (same : Same q q')
    (α : Type) (b : Buffers) (ring : Load .linuxRV) :
    checkCryptoLog α b ring q = checkCryptoLog α b ring q' := by
  unfold checkCryptoLog cryptoAllowed
  rw [same.sent,same.app.gate]

def BudgetReg (b : Buffers) (s : RAMMachine) (q : Quic.FramesOut.State) :=
  HasWord s 7 (b.limit - b.atByte q.app.wire.length) ∧ HasWord s 28 11

theorem checkCrypto (e : Loaded l a) (z : GateImage a ring) (rest : Children RAMMachine)
    (h : Live l a s 474 q) (fixed : FixedGate a.b q.app.gate) :
    let log := checkCryptoLog rest.Log a.b ring q
    ∃ t, Route engine .linuxRV a.b (gateChildren a ring rest) log s t ∧
      (if emitCrypto a.b q then Live l a t 522 q ∧ BudgetReg a.b t q else Live l a t 794 q) ∧
      ∀ charge, cost (gateCharge charge) log ≤ 68 := by
  obtain ⟨u,path,atGate⟩ := cryptoTest e h
  have route : Route engine .linuxRV a.b (gateChildren a ring rest)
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
  change Live l a v (if cryptoAllowed q then 512 else 794) q at afterGate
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
  obtain ⟨t,last,mem,remaining,reserve,next⟩ := cryptoRoom e afterGate.1 fit
  refine ⟨t,.append route (.append call (.block last (cryptoRoomScope e))),?_,fun charge => ?_⟩
  · change Active l a t (if free a.b q ≤ 11 then 794 else 522) q.app.wire.length at next
    by_cases short : free a.b q ≤ 11
    · rw [if_pos short] at next
      rw [decide_eq_false (Nat.not_lt.mpr short),if_neg (by decide)]
      exact afterGate.advance mem next
    · rw [if_neg short] at next
      rw [decide_eq_true (Nat.lt_of_not_ge short),if_pos rfl]
      exact ⟨afterGate.advance mem next,remaining,reserve⟩
  · rw [costAppend,costAppend,costSteps,costSteps]
    have := limit charge
    have tail : (cryptoRoomLog a.b).length ≤ 4 := Nat.le_of_ble_eq_true rfl
    omega

end Quic.FramesOut.RISCV64
