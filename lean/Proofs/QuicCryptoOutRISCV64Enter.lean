import Proofs.QuicCryptoOutRISCV64Live
import Proofs.QuicCryptoOutCapacity
import Proofs.QuicCryptoOutWords

noncomputable section
namespace Quic.CryptoOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


def checkLog (b : Buffers) (x : Input) : List Event :=
  let first := (pushLog b ++ beginLog b) ++ gateLog b
  let second := first ++ transcriptLog b x.request.transcript
  let third := second ++ slotLog b x.request.slot
  if 4080 < x.request.count then first
  else if 7440 - x.request.count < x.used then second
  else if x.payload ≠ 0 then third ++ queueLog b x.request.slot
  else third

theorem publicCheck {x y : Input} (b : Buffers) (h : Public x y) :
    checkLog b x = checkLog b y := by
  unfold checkLog
  rw [h.request,h.used,h.payload]

inductive Arrived (a : Invocation) (s : RAMMachine) : Prop where
  | reject (st : Active a s 194) (fail : a.x.answer = ⟨1,a.x.arena⟩)
  | allocate (st : Active a s 76) (good : a.x.Enough) (empty : a.x.payload = 0)
  | existing (st : Active a s 128) (good : a.x.Enough) (present : a.x.payload ≠ 0)

theorem checkEntry (e : Loaded load a) :
    ∃ z, Runs a (checkLog a.b a.x) a.initial z ∧
      Scoped .linuxRV a.b (checkLog a.b a.x) ∧ Arrived a z := by
  obtain ⟨s,r0,c0⟩ := push_all e
  obtain ⟨u,r1,c1⟩ := beginPath e c0
  obtain ⟨v,r2,c2⟩ := gate e c1
  have first := (r0.append r1).append r2
  have grant := ((pushScope e).append (beginScope e)).append (gateScope e)
  unfold checkLog
  dsimp only
  by_cases size : 4080 < a.x.request.count
  · rw [if_pos size] at c2 ⊢
    exact ⟨v,first,grant,.reject c2 (a.x.reject (fun h => Nat.not_lt.mpr h.1 size))⟩
  rw [if_neg size] at c2 ⊢
  have le := Nat.le_of_not_lt size
  obtain ⟨w,r3,c3⟩ := transcriptGate e c2 le
  have second := first.append r3
  have grant2 := grant.append (transcriptScope e)
  by_cases full : 7440 - a.x.request.count < a.x.used
  · rw [if_pos full] at c3 ⊢
    exact ⟨w,second,grant2,.reject c3 (a.x.reject (fun h => Nat.not_lt.mpr h.2.1 full))⟩
  rw [if_neg full] at c3 ⊢
  obtain ⟨y,r4,c4⟩ := slotGate e c3
  have third := second.append r4
  have grant3 := grant2.append (slotScope e)
  by_cases used : a.x.payload ≠ 0
  · rw [if_pos used] at c4 ⊢
    obtain ⟨z,r5,c5⟩ := queueGate e c4 le used
    refine ⟨z,third.append r5,grant3.append (queueScope e),?_⟩
    by_cases over : 4080 - a.x.request.count < a.x.queued
    · rw [if_pos over] at c5
      exact .reject c5 (a.x.reject (fun h => Nat.not_lt.mpr h.2.2 over))
    · rw [if_neg over] at c5
      exact .existing c5 ⟨le,Nat.le_of_not_lt full,Nat.le_of_not_lt over⟩ used
  · rw [if_neg used] at c4 ⊢
    have empty : a.x.payload = 0 := Decidable.byContradiction used
    refine ⟨y,third,grant3,.allocate c4 ⟨le,Nat.le_of_not_lt full,?_⟩ empty⟩
    rw [Input.queued,if_pos empty]
    exact Nat.zero_le _

end Quic.CryptoOut.RISCV64
