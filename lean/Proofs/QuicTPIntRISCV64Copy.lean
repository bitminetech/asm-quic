import Expected.QuicTPIntRISCV64Copy
import Proofs.QuicTPIntRISCV64CopySelect
import Proofs.QuicTPIntRISCV64WordLoop

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 1000000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

private theorem wordCount (v : CopyMaterial) : (copyWordData v).chunks.length = copyWords v := by
  simp [copyWordData]

private theorem prefix_le (v : CopyMaterial) : 8*copyWords v ≤ v.wire.length := by
  by_cases h : copyMask v.pointers = 0
  · rw [copyWords,if_pos h]
    omega
  · rw [copyWords,if_neg h,Nat.mul_zero]
    exact Nat.zero_le _

private theorem selected_path (s : RAMMachine) (base : Address) (stage : Fin 4) (v : CopyMaterial)
    (e : CopyEntry s base stage v) :
    CopyPath executeCopySelect s (if copyMask v.pointers = 0 then 4 else 3) (copySelected s base stage v) := by
  have step := (copy_select_equal s base stage v.pointers e.select).1
  have a := step 0 (fun impossible => (show (0 : Nat) ≠ 3 by decide) impossible |>.elim)
  have b := step 1 (fun impossible => (show (1 : Nat) ≠ 3 by decide) impossible |>.elim)
  have c := step 2 (fun impossible => (show (2 : Nat) ≠ 3 by decide) impossible |>.elim)
  by_cases h : copyMask v.pointers = 0
  · simp only [copySelected,if_pos h]
    exact .step a (.step b (.step c (.step (step 3 (fun _ => h)) (.done _))))
  · simp only [copySelected,if_neg h]
    exact .step a (.step b (.step c (.done _)))

private theorem image_congr (s t : RAMMachine) (v : ByteLoopData) (n : Nat) (eq : s.mem = t.mem) :
    (byteLoopImage s v n).mem = (byteLoopImage t v n).mem := by
  induction n with
  | zero => exact eq
  | succ n ih => simp only [byteLoopImage,patchRAM,ih]

theorem copy_equal : CopyExpected := by
  intro s base stage v e
  dsimp only
  let q := copySelected s base stage v
  let w := copyWordDone s base stage v
  let t := copyDone s base stage v
  obtain ⟨_,_,_,selectKept,selectMem⟩ := copy_select_equal s base stage v.pointers e.select
  obtain ⟨byteRan,byteMem,bytePC,byteKept,byteFrame⟩ := copy_byte_loop_equal w base stage (copyByteData v) e.bytes
  refine ⟨selected_path s base stage v e,?_,byteRan,bytePC,?_,?_,?_⟩
  · by_cases h : copyMask v.pointers = 0
    · have ran := (copy_word_loop_equal q base stage (copyWordData v) (e.word h)).1
      simpa only [w,copyWordDone,if_pos h,wordCount,q] using ran
    · simp only [copyWordDone,if_neg h,q]
      exact .done _
  · intro r pc next a b c d f g
    apply (byteKept r pc next a b c g).trans
    apply Eq.trans _ (selectKept r pc next d f)
    change w.regs.get? r = q.regs.get? r
    by_cases h : copyMask v.pointers = 0
    · have kept := (copy_word_loop_equal q base stage (copyWordData v) (e.word h)).2.2.2.1
      simpa only [w,copyWordDone,if_pos h,wordCount,q] using kept r pc next a b c g
    · simp only [w,copyWordDone,if_neg h,q]
  · intro addr outside
    have frame := byteFrame addr (by
      intro j hj
      apply outside (8*copyWords v+j)
      have len : (copyByteData v).wire.length = v.wire.length - 8*copyWords v := by
        simp [copyByteData]
      rw [len] at hj
      omega)
    apply frame.trans
    apply Eq.trans _ (congrArg (fun m => m[addr]?) selectMem)
    change w.mem[addr]? = q.mem[addr]?
    by_cases h : copyMask v.pointers = 0
    · have stays := (copy_word_loop_equal q base stage (copyWordData v) (e.word h)).2.2.2.2
      have frame := stays addr (by
        intro j hj b hb
        rw [wordCount] at hj
        change addr ≠ (v.physical (8 * j) + BitVec.ofNat 64 b).toNat
        rw [← e.contig j hj b hb]
        exact outside (8 * j + b) (by have le := prefix_le v; omega))
      simpa only [w,copyWordDone,if_pos h,wordCount,q] using frame
    · simp only [w,copyWordDone,if_neg h,q]
  · apply byteMem.trans
    apply image_congr
    by_cases h : copyMask v.pointers = 0
    · rw [if_pos h]
      have wordMem := (copy_word_loop_equal q base stage (copyWordData v) (e.word h)).2.1
      have congrImage (n : Nat) :
          (wordLoopImage q (copyWordData v) n).mem = (wordLoopImage s (copyWordData v) n).mem := by
        induction n with
        | zero => exact selectMem
        | succ n ih =>
          unfold wordLoopImage Quic.RISCV64.WordRAM.patchWord
          generalize List.range 8 = indices
          induction indices generalizing n with
          | nil => exact ih
          | cons i tail rest =>
            have congrPatches (a b : RAMMachine) (addresses : List Nat) (same : a.mem = b.mem) :
                (addresses.foldl (fun m j => patchRAM m
                  ((copyWordData v).physical n + BitVec.ofNat 64 j)
                  (((copyWordData v).chunks[n]! >>> (8 * j)).setWidth 8)) a).mem =
                (addresses.foldl (fun m j => patchRAM m
                  ((copyWordData v).physical n + BitVec.ofNat 64 j)
                  (((copyWordData v).chunks[n]! >>> (8 * j)).setWidth 8)) b).mem := by
              induction addresses generalizing a b with
              | nil => exact same
              | cons j js ih => exact ih _ _ (by simp only [patchRAM,same])
            exact congrPatches _ _ (i::tail) ih
      have final : w.mem = (wordLoopImage q (copyWordData v) (copyWords v)).mem := by
        simpa only [w,copyWordDone,if_pos h,wordCount,q] using wordMem
      exact final.trans (congrImage (copyWords v))
    · rw [if_neg h]
      change w.mem = s.mem
      simpa only [w,copyWordDone,copySelected,if_neg h] using selectMem

end Quic.TPInt.RISCV64
