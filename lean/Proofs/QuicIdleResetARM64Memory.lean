import Expected.QuicIdleResetARM64Core
import Proofs.QuicIdleResetARM64Through
import Proofs.QuicIdleResetARM64Finish

namespace Quic.IdleReset.ARM64

open Arm64
open Quic.PTOPeriodUncapped (apart connectionSize)
open Quic.PTOPeriodUncapped.ARM64 (addr ptr)
open Quic.IdleReset.ARM64.Frame (apartSymm frameImage separateOffset subApart word_roundtrip
  write64_canRead write64_canWrite write64_readOutside)

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

theorem memoryDisabled (s : State) (h : waitWord s = 0) :
    pathMemory s = storeWords s.mem (saveWords s) := by
  simp only [pathMemory, pathWords, if_pos h]

theorem memoryActive (s : State) (h : waitWord s ≠ 0) : pathMemory s = returnedMemory s := by
  simp only [pathMemory, pathWords, if_neg h, returnedMemory, storeWords, List.foldl_append]
  cases (Quic.PTOPeriodUncapped.result (ptoInputs (inputs s))).2 <;> rfl

theorem pathDisjoint (s : State) {a : Word} {n : Nat} (h : apart a n (frameBase s) 64) :
    ∀ w ∈ pathWords s, apart a n w.1 8 := by
  unfold pathWords
  split
  · exact disjointSaved s h
  · intro w hw
    rw [List.mem_append] at hw
    rcases hw with hw | hw
    · exact disjointCall s h w hw
    · have out : apart a n (frameBase s+56) 8 := by
        simpa only [BitVec.add_zero] using subApart h (i := 0) (j := 56) (m := n) (n := 8)
          (by omega) (by decide)
      cases hp : (Quic.PTOPeriodUncapped.result (ptoInputs (inputs s))).2 with
      | none => rw [hp] at hw; cases hw
      | some p =>
        rw [hp] at hw
        simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hw
        subst w
        exact out

private theorem outsideFrameWord (m : Memory) (f : Word) (i j : Nat) (h : i+8 ≤ j)
    (bound : j+8 ≤ 2^64) (v : Word) :
    (m.write64 (f+BitVec.ofNat 64 j) v).read64 (f+BitVec.ofNat 64 i) =
      m.read64 (f+BitVec.ofNat 64 i) :=
  write64_readOutside _ _ _ _ (separateOffset _ h bound)

theorem pathSavedWord (s : State) (i : Nat) (ok : i = 0 ∨ i = 8 ∨ i = 16 ∨ i = 24 ∨ i = 32) :
    (pathMemory s).read64 (frameBase s+BitVec.ofNat 64 i) =
      if i = 0 then ptr s 29 else if i = 8 then ptr s 30 else if i = 16 then ptr s 0
      else if i = 24 then ptr s 1 else ptr s 2 := by
  let f := frameBase s
  let readAt := fun m : Memory => m.read64 (f+BitVec.ofNat 64 i)
  let m0 := s.mem.write64 f (ptr s 29)
  let m1 := m0.write64 (f+8) (ptr s 30)
  let m2 := m1.write64 (f+16) (ptr s 0)
  let m3 := m2.write64 (f+24) (ptr s 1)
  let m4 := m3.write64 (f+32) (ptr s 2)
  let m5 := m4.write64 (f+40) (waitWord s)
  let m6 := m5.write64 (f+48) 2
  have high : i+8 ≤ 40 := by rcases ok with h|h|h|h|h <;> omega
  have trimmed : readAt (pathMemory s) = readAt m4 := by
    by_cases active : waitWord s = 0
    · rw [memoryDisabled s active]
      rfl
    · rw [memoryActive s active]
      have main : readAt m6 = readAt m4 :=
        (outsideFrameWord m5 f i 48 (by omega) (by decide) _).trans
          (outsideFrameWord m4 f i 40 high (by decide) _)
      unfold returnedMemory
      split
      · exact main
      · exact (outsideFrameWord m6 f i 56 (by omega) (by decide) _).trans main
  change readAt (pathMemory s) = _
  rw [trimmed]
  rcases ok with rfl|rfl|rfl|rfl|rfl
  · have own : m0.read64 (f+0#64) = ptr s 29 := by
      rw [BitVec.add_zero]; exact word_roundtrip _ _ _
    exact (outsideFrameWord m3 f 0 32 (by decide) (by decide) _).trans
      ((outsideFrameWord m2 f 0 24 (by decide) (by decide) _).trans
        ((outsideFrameWord m1 f 0 16 (by decide) (by decide) _).trans
          ((outsideFrameWord m0 f 0 8 (by decide) (by decide) _).trans own)))
  · exact (outsideFrameWord m3 f 8 32 (by decide) (by decide) _).trans
      ((outsideFrameWord m2 f 8 24 (by decide) (by decide) _).trans
        ((outsideFrameWord m1 f 8 16 (by decide) (by decide) _).trans (word_roundtrip _ _ _)))
  · exact (outsideFrameWord m3 f 16 32 (by decide) (by decide) _).trans
      ((outsideFrameWord m2 f 16 24 (by decide) (by decide) _).trans (word_roundtrip _ _ _))
  · exact (outsideFrameWord m3 f 24 32 (by decide) (by decide) _).trans (word_roundtrip _ _ _)
  · exact word_roundtrip _ _ _

theorem pathWaitWord (s : State) (h : waitWord s ≠ 0) :
    (pathMemory s).read64 (frameBase s+40) = waitWord s := by
  rw [memoryActive s h]
  let f := frameBase s
  let m5 := (storeWords s.mem (saveWords s)).write64 (f+40) (waitWord s)
  let m6 := m5.write64 (f+48) 2
  have main : m6.read64 (f+40) = waitWord s :=
    (outsideFrameWord m5 f 40 48 (by decide) (by decide) _).trans (word_roundtrip _ _ _)
  unfold returnedMemory
  split
  · exact main
  · exact (outsideFrameWord m6 f 40 56 (by decide) (by decide) _).trans main

theorem pathPTO (s : State) (h : waitWord s ≠ 0) (p : Word)
    (hp : (Quic.PTOPeriodUncapped.result (ptoInputs (inputs s))).2 = some p) :
    (pathMemory s).read64 (frameBase s+56) = p := by
  rw [memoryActive s h, returnedMemory, hp]
  exact word_roundtrip _ _ _

theorem pathWritable (m : Memory) (stores : List (Word × Word)) (p : Word) (n : Nat)
    (h : m.canWrite p n = true) : (storeWords m stores).canWrite p n = true := by
  induction stores generalizing m with
  | nil => exact h
  | cons w rest ih =>
    exact ih (m.write64 w.1 w.2) ((write64_canWrite _ _ _ _ _).trans h)

end Quic.IdleReset.ARM64
