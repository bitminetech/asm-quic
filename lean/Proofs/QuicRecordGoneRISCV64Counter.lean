import Proofs.QuicRecordGoneRISCV64SpaceFound
import Proofs.QuicRecordGoneGeometry

noncomputable section
namespace Quic.RecordGone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


def spacePtr (a : Invocation) := connection a + spaceWord a
def countPtr (a : Invocation) := spacePtr a + 488
def countPos (a : Invocation) := elicitingOffset (req a) (info (arena a a.initial) (req a))
def pending (a : Invocation) := countWord (arena a a.initial) (req a)
def reduced (a : Invocation) := subtract (pending a) 1
def counted (a : Invocation) :=
  StreamLost.writeWord (afterFlight (arena a a.initial) (req a)) (countPos a) (reduced a)

theorem countField (a : Invocation) : Field (buffers a) (countPtr a) (countPos a) := by
  let n := numberSpace (arena a a.initial) (req a)
  have options : n = 344 ∨ n = 840 ∨ n = 1336 := space_offset _ _
  have word : spaceWord a = BitVec.ofNat 64 n := by
    rw [spaceWord,pn,index_eq];rfl
  have member : Field (buffers a) (connection a + BitVec.ofNat 64 (n+488))
      ((req a).connection + (n+488)) :=
    a.input.connField (n+488) (by omega) (by omega)
  rw [BitVec.ofNat_add,← BitVec.add_assoc,← Nat.add_assoc] at member
  unfold countPtr spacePtr
  rw [word];exact member

theorem count_read (e : Loaded l a) (h : SpaceFound a s) :
    mappedBytes (mapping a s) (countPtr a) 8 = pending a :=
  (prior_word h.view e (countField a)).trans (prior_count a.input.valid)

theorem reduced_eq (a : Invocation) :
    reduced a = if pending a = 0 then 0 else pending a - 1 := by
  unfold reduced subtract
  have test : (1 : Address) ≤ pending a ↔ pending a ≠ 0 := by
    rw [BitVec.le_def]
    have eq : pending a = 0 ↔ (pending a).toNat = 0 :=
      ⟨fun h => h ▸ rfl,fun h => BitVec.eq_of_toNat_eq h⟩
    change 1 ≤ (pending a).toNat ↔ ¬ pending a = 0
    rw [eq]
    omega
  by_cases h : pending a = 0
  · rw [if_pos h,if_neg (fun q => test.mp q h)]
  rw [if_neg h,if_pos (test.mpr h)]

theorem account_result (a : Invocation) :
    account (arena a a.initial) (req a) =
      if eliciting (arena a a.initial) (req a) then counted a
      else afterFlight (arena a a.initial) (req a) := account_eq a.input.valid

end Quic.RecordGone.RISCV64