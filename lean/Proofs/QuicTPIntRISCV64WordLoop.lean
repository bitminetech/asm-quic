import Expected.QuicTPIntRISCV64WordLoop
import Proofs.QuicTPIntRISCV64WordCopy
import Proofs.QuicTPIntRISCV64ByteLoop

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

private theorem oneIteration (s : RAMMachine) (base : Address) (stage : Fin 4)
    (v : WordCopyData) (e : WordCopyEntry s base stage v) :
    CopyPath executeWordCopy s 7 (wordState s base stage v 7) := by
  have h := (copy_word_equal s base stage v e).1
  exact .step (h 0) (.step (h 1) (.step (h 2) (.step (h 3) (.step (h 4) (.step (h 5)
    (.step (h 6) (.done _)))))))

private theorem wordLoopPrefix (s : RAMMachine) (base : Address) (stage : Fin 4) (v : WordLoopData)
    (e : WordLoopEntry s base stage v) (n : Nat) (within : n ≤ v.chunks.length) :
    CopyPath executeWordCopy s (7*n) (wordLoopState s base stage v n) ∧
    (wordLoopState s base stage v n).mem = (wordLoopImage s v n).mem ∧
    (∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x11 →
      r ≠ .x12 → r ≠ .x15 → (wordLoopState s base stage v n).regs.get? r = s.regs.get? r) := by
  induction n with
  | zero => exact ⟨.done _,rfl,fun _ _ _ _ _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨ran,mem,kept⟩ := ih (by omega)
    let q := wordLoopState s base stage v n
    let d := wordLoopData v n
    have entry := e.iteration n (by omega)
    have ⟨_,_,_,_,_,after,frame⟩ := copy_word_equal q base stage d entry
    have next := ran.append (oneIteration q base stage d entry)
    refine ⟨?_,?_,?_⟩
    · have count : 7 + 7*n = 7*(n+1) := by omega
      rw [← count]
      exact next
    · change (wordState q base stage d 7).mem = (patchWord (wordLoopImage s v n) _ _).mem
      rw [after]
      have same (a b : RAMMachine) (address value : Address) (eq : a.mem = b.mem) :
          (patchWord a address value).mem = (patchWord b address value).mem := by
        unfold patchWord
        generalize List.range 8 = indices
        induction indices generalizing a b with
        | nil => exact eq
        | cons i tail ih => exact ih _ _ (by simp only [patchRAM,eq])
      exact same _ _ _ _ mem
    · intro r pc npc a b c data
      exact (frame r pc npc a b c data).trans (kept r pc npc a b c data)

private theorem wordFrame (s : RAMMachine) (v : WordLoopData) (n p : Nat)
    (out : ∀ j < n, ∀ b < 8, p ≠ (v.physical j + BitVec.ofNat 64 b).toNat) :
    (wordLoopImage s v n).mem[p]? = s.mem[p]? := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (patchWord_outside (wordLoopImage s v n) (v.physical n) v.chunks[n]! p
      (fun b hb => out n (by omega) b hb)).trans (ih (fun j hj => out j (by omega)))

theorem copy_word_loop_equal : WordLoopExpected := by
  intro s base stage v e
  dsimp only
  let n := v.chunks.length
  let head := wordLoopState s base stage v n
  obtain ⟨ran,mem,kept⟩ := wordLoopPrefix s base stage v e n (Nat.le_refl _)
  have exit := copy_word_exit_equal head base stage (BitVec.ofNat 64 v.tail) e.done
  refine ⟨?_,mem,read_put _ _ _,?_,?_⟩
  · have full := ran.append (.step exit (.done _))
    simpa only [Nat.add_comm 1] using full
  · intro r pc next a b c d
    simpa only [wordExit,wordBefore,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next] using
      kept r pc next a b c d
  · intro p outside
    exact (congrArg (fun m => m[p]?) mem).trans (wordFrame s v n p outside)

end Quic.TPInt.RISCV64
