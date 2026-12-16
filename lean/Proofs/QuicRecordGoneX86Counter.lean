import Proofs.QuicRecordGoneX86SpaceFound
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


def spacePtr (a : Invocation os) := connection a + spaceWord a
def countPtr (a : Invocation os) := spacePtr a + 488
def countPos (a : Invocation os) := elicitingOffset (req a) (info (arena a a.initial) (req a))
def pending (a : Invocation os) := countWord (arena a a.initial) (req a)
def reduced (a : Invocation os) := subtract (pending a) 1
def counted (a : Invocation os) :=
  StreamLost.writeWord (afterFlight (arena a a.initial) (req a)) (countPos a) (reduced a)

theorem countField (a : Invocation os) : Field (buffers a) (countPtr a) (countPos a) := by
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
    s.mem.readSize .q (countPtr a) = pending a :=
  (prior_word h.view e (countField a)).trans (prior_count a.input.valid)

theorem reduced_eq (a : Invocation os) :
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

theorem account_result (a : Invocation os) :
    account (arena a a.initial) (req a) =
      if eliciting (arena a a.initial) (req a) then counted a
      else afterFlight (arena a a.initial) (req a) := account_eq a.input.valid

end Quic.RecordGone.X86_64