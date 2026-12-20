import Proofs.QuicOnClientHelloHeaderCharge
import Proofs.QuicOnClientHelloX86HeaderRun

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.TPRead (Wire)

open Quic.OnEE (word_read)

variable {α : Type}

theorem compressionCost (p : Profile) (b : Buffers) (cur : Address) (xs : Wire) (count : α → Nat) :
    cost (wordCharge (octetCharge count)) (compressionLog p b cur α xs) ≤ 128 := by
  simp only [compressionLog]
  repeat' first | split
  all_goals
    simp only [Octet.fieldLog,Octet.decodeLog,costAppend,costSteps,costNested,wordCharge,octetCharge]
    exact Nat.le_of_ble_eq_true rfl

theorem blockCost (p : Profile) (b : Buffers) (cur : Address) (xs : Wire) (count : α → Nat) :
    cost (wordCharge count) (checkBlockLog p b cur α xs) ≤ 64 := by
  unfold checkBlockLog
  split <;>
    simp only [blockReadLog,fieldLog,decodeLog,costAppend,costSteps,costNested,wordCharge] <;>
    exact Nat.le_of_ble_eq_true rfl

theorem suitesCost (p : Profile) (b : Buffers) (xs : Wire) (count : α → Nat) :
    cost (wordCharge (octetCharge count)) (suitesLog p b xs α) ≤ 24 * xs.length + 256 := by
  rw [suitesLog,costAppend]
  have bound : cost (wordCharge (octetCharge count))
        (checkedSuiteLog p b α ++ (saveEndLog p b).map Observation.step) ≤ 254 := by
      simp only [checkedSuiteLog,suiteLengthLog,beforeSuites,checkedSessionLog,lengthLog,
        advanceLog,if_neg (by decide : ¬False),checkedLog,legacyLog,fieldLog,decodeLog,
        Octet.fieldLog,Octet.decodeLog,costAppend,costSteps,costNested,wordCharge,octetCharge]
      exact Nat.le_of_ble_eq_true rfl
  have := suiteLoopCost p b (b.start+2+32+1+2) xs (octetCharge count)
  omega

theorem headerCost (p : Profile) (b : Buffers) (path : HeaderPath) (count : α → Nat) :
    cost (wordCharge (octetCharge count)) (headerLog p b α path) ≤ 24 * path.suiteBytes + 512 := by
  have err (code : Nat) : (prefixErrorLog p b code).length ≤ 64 := by
    unfold prefixErrorLog
    split <;> exact Nat.le_of_ble_eq_true rfl
  cases path with
  | odd data =>
    rw [headerLog,HeaderPath.suiteBytes,oddSuiteListLog,costAppend,costAppend,costSteps,costSteps]
    have small : (decodeErrorLog b).length + (restoreLog p b).length ≤ 64 :=
      Nat.le_of_ble_eq_true rfl
    have := suitesCost p b data count
    omega
  | methods n body code =>
    rw [headerLog,HeaderPath.suiteBytes,afterSuites,costAppend,costAppend,costSteps]
    have := suitesCost p b (body.take n) count
    rw [List.length_take] at this
    have := compressionCost p b (cipherEnd b n) (body.drop n) count
    have := err code
    unfold cipherEnd at *
    omega
  | block n body tail =>
    rw [headerLog,HeaderPath.suiteBytes,afterSuites,costAppend,costAppend,costAppend,costSteps]
    have := suitesCost p b (body.take n) count
    rw [List.length_take] at this
    have := compressionCost p b (cipherEnd b n) (body.drop n) count
    have := blockCost p b (blockStart b n) tail (octetCharge count)
    have := err 306
    unfold cipherEnd at *
    omega
  | ready data =>
    rw [headerLog,HeaderPath.suiteBytes,costAppend,costAppend]
    have := suitesCost p b data count
    have := compressionCost p b (cipherEnd b data.length) [1,0] count
    have := blockCost p b (blockStart b data.length) [0,0] (octetCharge count)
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

end Quic.OnClientHello.X86_64
