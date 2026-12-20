import Proofs.QuicOnClientHelloHeaderCharge
import Proofs.QuicOnClientHelloRISCV64HeaderRun

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)

open Quic.OnEE (word_read)

variable {α : Type}

theorem compressionCost (b : Buffers) (cur : Address) (xs : Wire) (count : α → Nat) :
    cost (wordCharge (octetCharge count)) (compressionLog b cur α xs) ≤ 128 := by
  simp only [compressionLog]
  repeat' first | split
  all_goals
    simp only [Octet.fieldLog,Octet.decodeLog,costAppend,costSteps,costNested,wordCharge,octetCharge]
    exact Nat.le_of_ble_eq_true rfl

theorem blockCost (b : Buffers) (cur : Address) (xs : Wire) (count : α → Nat) :
    cost (wordCharge count) (checkBlockLog b cur α xs) ≤ 64 := by
  unfold checkBlockLog
  split <;>
    simp only [blockReadLog,fieldLog,decodeLog,costAppend,costSteps,costNested,wordCharge] <;>
    exact Nat.le_of_ble_eq_true rfl

theorem suitesCost (b : Buffers) (xs : Wire) (count : α → Nat) :
    cost (wordCharge (octetCharge count)) (suitesLog b xs α) ≤ 24 * xs.length + 256 := by
  rw [suitesLog,costAppend]
  have bound : cost (wordCharge (octetCharge count))
        (checkedSuiteLog b α ++ (saveEndLog b).map Observation.step) ≤ 254 := by
      simp only [checkedSuiteLog,suiteLengthLog,beforeSuites,checkedSessionLog,lengthLog,
        advanceLog,if_neg (by decide : ¬False),checkedLog,legacyLog,fieldLog,decodeLog,
        Octet.fieldLog,Octet.decodeLog,costAppend,costSteps,costNested,wordCharge,octetCharge]
      exact Nat.le_of_ble_eq_true rfl
  have := suiteLoopCost b (b.start+2+32+1+2) xs (octetCharge count)
  omega

theorem headerCost (b : Buffers) (path : HeaderPath) (count : α → Nat) :
    cost (wordCharge (octetCharge count)) (headerLog b α path) ≤ 24 * path.suiteBytes + 512 := by
  have err (code : Nat) : (prefixErrorLog b code).length ≤ 64 := by
    unfold prefixErrorLog
    split <;> exact Nat.le_of_ble_eq_true rfl
  cases path with
  | odd data =>
    rw [headerLog,HeaderPath.suiteBytes,oddSuiteListLog,costAppend,costAppend,costSteps,costSteps]
    have small : (decodeErrorLog b).length + (restoreLog b).length ≤ 64 :=
      Nat.le_of_ble_eq_true rfl
    have := suitesCost b data count
    omega
  | methods n body code =>
    rw [headerLog,HeaderPath.suiteBytes,afterSuites,costAppend,costAppend,costSteps]
    have := suitesCost b (body.take n) count
    rw [List.length_take] at this
    have := compressionCost b (cipherEnd b n) (body.drop n) count
    have := err code
    unfold cipherEnd at *
    omega
  | block n body tail =>
    rw [headerLog,HeaderPath.suiteBytes,afterSuites,costAppend,costAppend,costAppend,costSteps]
    have := suitesCost b (body.take n) count
    rw [List.length_take] at this
    have := compressionCost b (cipherEnd b n) (body.drop n) count
    have := blockCost b (blockStart b n) tail (octetCharge count)
    have := err 306
    unfold cipherEnd at *
    omega
  | ready data =>
    rw [headerLog,HeaderPath.suiteBytes,costAppend,costAppend]
    have := suitesCost b data count
    have := compressionCost b (cipherEnd b data.length) [1,0] count
    have := blockCost b (blockStart b data.length) [0,0] (octetCharge count)
    omega
  | random left =>
    simp only [headerLog,HeaderPath.suiteBytes,truncatedLog,advanceLog]
    split <;>
      simp only [checkedLog,legacyLog,fieldLog,decodeLog,costAppend,costSteps,costNested,wordCharge] <;>
      exact Nat.le_of_ble_eq_true rfl
  | _ =>
    simp only [headerLog,HeaderPath.suiteBytes,mismatchLog,nonemptySessionLog,shortSuiteLengthLog,
      longSuiteListLog,checkedSuiteLog,suiteLengthLog,beforeSuites,checkedSessionLog,lengthLog,
      advanceLog,if_neg (by decide : ¬False),checkedLog,legacyLog,fieldLog,decodeLog,Octet.fieldLog,
      Octet.decodeLog,costAppend,costSteps,costNested,wordCharge,octetCharge]
    exact Nat.le_of_ble_eq_true rfl

end Quic.OnClientHello.RISCV64
