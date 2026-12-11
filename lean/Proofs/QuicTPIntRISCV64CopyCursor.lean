import Expected.QuicTPIntRISCV64CopyCursor
import Proofs.QuicTPIntRISCV64Copy

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 1000000
set_option maxHeartbeats 1400000

theorem copy_cursor_equal : CopyCursorExpected := by
  intro s base stage v e dst
  dsimp only
  let q := copySelected s base stage v
  let w := copyWordDone s base stage v
  let len := (copyByteData v).wire.length
  let before := byteLoopState w base stage (copyByteData v) len
  have tailLength : len = v.wire.length - 8*copyWords v := by simp [len,copyByteData]
  have fit : 8*copyWords v ≤ v.wire.length := by
    by_cases aligned : copyMask v.pointers = 0
    · rw [copyWords,if_pos aligned]
      omega
    · rw [copyWords,if_neg aligned,Nat.mul_zero]
      exact Nat.zero_le _
  have chunks : (copyWordData v).chunks.length = copyWords v := by simp [copyWordData]
  have qdst : q.regs.get? .x10 = some v.pointers.dst :=
    ((copy_select_equal s base stage v.pointers e.select).2.2.2.1 .x10
      (by decide) (by decide) (by decide) (by decide)).trans dst
  have zero : v.pointers.dst + BitVec.ofNat 64 0 = v.pointers.dst := BitVec.add_zero _
  have wdst : w.regs.get? .x10 = some (v.pointers.dst + BitVec.ofNat 64 (8*copyWords v)) := by
    by_cases aligned : copyMask v.pointers = 0
    · have afterWords : (wordLoopState q base stage (copyWordData v) (copyWords v)).regs.get? .x10 =
          some (v.pointers.dst + BitVec.ofNat 64 (8*copyWords v)) := by
        cases h : copyWords v with
        | zero => exact qdst.trans (congrArg some zero.symm)
        | succ n =>
          have hn : n < (copyWordData v).chunks.length := by rw [chunks,h]; omega
          let d := wordLoopData (copyWordData v) n
          let a := wordLoopState q base stage (copyWordData v) n
          have step := (copy_word_equal a base stage d ((e.word aligned).iteration n hn)).2.2.1
          change (wordState a base stage d 7).regs.get? .x10 = _
          rw [step]
          change some (v.pointers.dst+BitVec.ofNat 64 (8*n)+BitVec.ofNat 64 8) = _
          rw [BitVec.add_assoc,← BitVec.ofNat_add]
          rfl
      simpa (disch := decide) only [w,copyWordDone,if_pos aligned,wordExit,wordBefore,read_put_other,q] using afterWords
    · have n : copyWords v = 0 := by simp only [copyWords,if_neg aligned]
      simpa only [w,copyWordDone,if_neg aligned,n,Nat.mul_zero,zero,q]
        using qdst
  have bdst : before.regs.get? .x10 = some (v.pointers.dst + BitVec.ofNat 64 v.wire.length) := by
    have total : 8*copyWords v+len = v.wire.length := by omega
    cases h : len with
    | zero =>
      have noTail : 8*copyWords v = v.wire.length := by omega
      simpa only [before,h,byteLoopState,noTail] using wdst
    | succ n =>
      have hn : n < (copyByteData v).wire.length := by change n < len; rw [h]; omega
      let a := byteLoopState w base stage (copyByteData v) n
      let d := byteLoopData (copyByteData v) n
      have step := (copy_byte_equal a base stage d (e.bytes.iteration n hn)).2.2.1
      have out : before = byteState a base stage d 7 := by rw [show before = byteLoopState w base stage (copyByteData v) len by rfl,h]; rfl
      rw [out,step]
      change some (v.pointers.dst+BitVec.ofNat 64 (8*copyWords v)+BitVec.ofNat 64 n+1) = _
      have count : 8*copyWords v+(n+1) = v.wire.length := by omega
      change some (v.pointers.dst+BitVec.ofNat 64 (8*copyWords v)+BitVec.ofNat 64 n+BitVec.ofNat 64 1) = _
      rw [BitVec.add_assoc,← BitVec.ofNat_add,BitVec.add_assoc,← BitVec.ofNat_add,count]
  constructor
  · simpa (disch := decide) only [copyDone,byteExit,byteBefore,read_put_other] using bdst
  · simpa (disch := decide) only [copyDone,byteExit,byteBefore,read_put_other] using e.bytes.done.count

end Quic.TPInt.RISCV64
