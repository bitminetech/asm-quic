import Expected.QuicTPIntRISCV64ByteLoop
import Proofs.QuicTPIntRISCV64ByteCopy

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

theorem CopyPath.append {exec s a b m n}
    (head : CopyPath exec s m a) (tail : CopyPath exec a n b) :
    CopyPath exec s (n+m) b := by
  induction head with
  | done => exact tail
  | step step _ ih => exact .step step (ih tail)

private theorem oneIteration (s : RAMMachine) (base : Address) (stage : Fin 4)
    (v : ByteCopyData) (e : ByteCopyEntry s base stage v) :
    CopyPath executeByteCopy s 7 (byteState s base stage v 7) := by
  have h := (copy_byte_equal s base stage v e).1
  exact .step (h 0) (.step (h 1) (.step (h 2) (.step (h 3) (.step (h 4) (.step (h 5)
    (.step (h 6) (.done _)))))))

private theorem byteLoopPrefix (s : RAMMachine) (base : Address) (stage : Fin 4) (v : ByteLoopData)
    (e : ByteLoopEntry s base stage v) (n : Nat) (within : n ≤ v.wire.length) :
    CopyPath executeByteCopy s (7*n) (byteLoopState s base stage v n) ∧
    (byteLoopState s base stage v n).mem = (byteLoopImage s v n).mem ∧
    (∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x11 →
      r ≠ .x12 → r ≠ .x15 → (byteLoopState s base stage v n).regs.get? r = s.regs.get? r) := by
  induction n with
  | zero => exact ⟨.done _,rfl,fun _ _ _ _ _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨ran,mem,kept⟩ := ih (by omega)
    let q := byteLoopState s base stage v n
    let d := byteLoopData v n
    have entry := e.iteration n (by omega)
    have ⟨_,_,_,_,_,after,frame⟩ := copy_byte_equal q base stage d entry
    have next := ran.append (oneIteration q base stage d entry)
    refine ⟨?_,?_,?_⟩
    · have count : 7 + 7*n = 7*(n+1) := by omega
      rw [← count]
      exact next
    · change (byteState q base stage d 7).mem = (patchRAM (byteLoopImage s v n) _ _).mem
      rw [after]
      simp only [patchRAM,q,d,byteLoopData,mem]
    · intro r pc npc a b c data
      exact (frame r pc npc a b c data).trans (kept r pc npc a b c data)

private theorem byteFrame (s : RAMMachine) (v : ByteLoopData) (n p : Nat)
    (out : ∀ j < n, p ≠ (v.physical j).toNat) : (byteLoopImage s v n).mem[p]? = s.mem[p]? := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [byteLoopImage,patchRAM,Std.ExtHashMap.getElem?_insert,beq_iff_eq]
    have clear : (v.physical n).toNat ≠ p := Ne.symm (out n (by omega))
    rw [if_neg clear]
    exact ih (fun j hj => out j (by omega))

theorem copy_byte_loop_equal : ByteLoopExpected := by
  intro s base stage v e
  dsimp only
  let n := v.wire.length
  let head := byteLoopState s base stage v n
  obtain ⟨ran,mem,kept⟩ := byteLoopPrefix s base stage v e n (Nat.le_refl _)
  have exit := copy_byte_exit_equal head base stage e.done
  refine ⟨?_,mem,read_put _ _ _,?_,?_⟩
  · have full := ran.append (.step exit (.done _))
    simpa only [Nat.add_comm 1] using full
  · intro r pc next a b c d
    simpa only [byteExit,byteBefore,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next] using
      kept r pc next a b c d
  · intro p outside
    exact (congrArg (fun m => m[p]?) mem).trans (byteFrame s v n p outside)

end Quic.TPInt.RISCV64
