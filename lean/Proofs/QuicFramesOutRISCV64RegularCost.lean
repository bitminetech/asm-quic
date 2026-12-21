import Proofs.QuicFramesOutRISCV64Regular
import Proofs.QuicFramesOutRISCV64Suffix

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

variable {α : Type}

open Quic.StreamFrame.Registered (Placed)
open Quic.StreamFree.Registered (wordAt)

theorem walkCost (b : Buffers) (k : VarField) (off i n : Nat) :
    (walkLog b k off i n).length = 1 + 7*n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [walkLog,List.length_append,ih]
    have : (walkStep b k off i).length = 7 := rfl
    omega

theorem copyBound (b : Buffers) (k : VarField) (off n : Nat) (small : n ≤ 8) :
    (copyLog b k off n).length ≤ 66 := by
  have enter : (enterLog b k).length = 6 := rfl
  have al : (alignedLog b k).length = 2 := rfl
  have un : (unalignedLog b k).length = 1 := rfl
  have test : (checkLog b k).length = 1 := rfl
  have full : (fullLog b k off).length = 9 := rfl
  unfold copyLog
  split
  · unfold chooseLog
    split <;> simp only [List.length_append,walkCost] <;> omega
  · simp only [List.length_append,walkCost];omega

theorem regularBound (charge : α → Nat) (a : Invocation) :
    cost (spaceCharge (varintCharge charge)) (regularTrace α a) ≤ 288 := by
  have outside := earlyBound (varintCharge (α := PutLog) charge) a
  have suffix : (suffixLog a.b (closeBody a.b).length).length ≤ 7 := by
    unfold suffixLog
    split <;> exact Nat.le_of_ble_eq_true rfl
  have encode : cost (spaceCharge (varintCharge charge))
      ((errorTrace α a.b).map (relabel Sum.inr)) ≤ 76 := by
    unfold errorTrace tagLog
    split <;> exact Nat.le_of_ble_eq_true rfl
  have transfer : (errorCopyLog a.b 1).length ≤ 66 := by
    exact copyBound _ _ _ _ (VarField.error.small _)
  simp only [earlyTrace,costAppend,costSteps] at outside
  simp only [regularTrace,costAppend,costSteps]
  omega

end Quic.FramesOut.RISCV64
