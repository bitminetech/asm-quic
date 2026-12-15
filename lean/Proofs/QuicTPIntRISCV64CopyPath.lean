import Proofs.QuicTPIntRISCV64Path

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {base : Address} {p : CallPlan} {s t : RAMMachine}

private theorem selectSteps (away : Away base p.target) {stage : Fin 4} {v : CopyMaterial}
    (e : CopySelectEntry s base stage v.pointers) :
    Until base p s (copySelected s base stage v) := by
  have tags : ∀ k : Fin 4, ∀ i : Fin 4,
      selectOffset k i.val < 368 ∧ blockAt (selectOffset k i.val) = .selectCopy := by decide +kernel
  have run := (copy_select_equal _ _ _ _ e).1
  have one (i : Fin 4) (h : i.val = 3 → copyMask v.pointers = 0) :
      Until base p (selectState s base stage v.pointers i.val) (selectState s base stage v.pointers (i.val+1)) := by
    refine sitePath away (tags stage i) ?_ (run i h)
    change (selectState s base stage v.pointers i.val).regs.get? .PC = some (selectPC base stage i.val)
    have ks := (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 from by decide) i
    rcases ks with rfl | rfl | rfl | rfl
    · exact e.pc
    · exact read_put _ _ _
    · exact read_put _ _ _
    · change (selectState s base stage v.pointers 3).regs.get? .PC = _
      simp only [selectState,h rfl, if_true,selectAfter,read_put]
      rfl
  have first := (one 0 (by intro eq; contradiction)).trans ((one 1 (by intro eq; contradiction)).trans (one 2 (by intro eq; contradiction)))
  unfold copySelected
  split
  · rename_i mask
    exact first.trans (one 3 (fun _ => mask))
  · exact first

private theorem wordSteps (away : Away base p.target) {stage : Fin 4} {v : WordLoopData}
    (e : WordLoopEntry s base stage v) :
    Until base p s (wordExit (wordLoopState s base stage v v.chunks.length) base stage) := by
  have tags : ∀ k : Fin 4, ∀ i : Fin 7,
      wordOffset k i.val < 368 ∧ blockAt (wordOffset k i.val) = .word := by decide +kernel
  have it (j : Fin v.chunks.length) : Until base p (wordLoopState s base stage v j.val)
      (wordLoopState s base stage v (j.val+1)) := by
    have g := e.iteration j.val j.isLt
    let q := wordLoopState s base stage v j.val
    let d := wordLoopData v j.val
    have run := (copy_word_equal q base stage d g).1
    exact pathOfSteps (wordState q base stage d) 7 (fun i =>
      sitePath away (tags stage i) (wordAtPCStep q base stage d g i) (run i))
  have path := pathOfSteps (wordLoopState s base stage v) v.chunks.length it
  exact path.trans (sitePath away (tags stage 0) e.done.pc (copy_word_exit_equal _ _ _ _ e.done))

private theorem byteSteps (away : Away base p.target) {stage : Fin 4} {v : ByteLoopData}
    (e : ByteLoopEntry s base stage v) :
    Until base p s (byteExit (byteLoopState s base stage v v.wire.length) base stage) := by
  have tags : ∀ k : Fin 4, ∀ i : Fin 7,
      byteOffset k i.val < 368 ∧ blockAt (byteOffset k i.val) = .byte := by decide +kernel
  have it (j : Fin v.wire.length) : Until base p (byteLoopState s base stage v j.val)
      (byteLoopState s base stage v (j.val+1)) := by
    have g := e.iteration j.val j.isLt
    let q := byteLoopState s base stage v j.val
    let d := byteLoopData v j.val
    have run := (copy_byte_equal q base stage d g).1
    exact pathOfSteps (byteState q base stage d) 7 (fun i =>
      sitePath away (tags stage i) (byteAtPCStep q base stage d g i) (run i))
  have path := pathOfSteps (byteLoopState s base stage v) v.wire.length it
  exact path.trans (sitePath away (tags stage 0) e.done.pc (copy_byte_exit_equal _ _ _ e.done))

theorem copyPath (away : Away base p.target) {stage : Fin 4} {v : CopyMaterial}
    (e : CopyEntry s base stage v) : Until base p s (copyDone s base stage v) := by
  have path : Until base p (copySelected s base stage v) (copyWordDone s base stage v) := by
    unfold copyWordDone
    dsimp only
    split
    · rename_i ok
      have run := wordSteps away (e.word ok)
      have count : (copyWordData v).chunks.length = copyWords v := by simp [copyWordData]
      rw [count] at run
      exact run
    · exact .done _
  exact (selectSteps (v := v) away e.select).trans (path.trans (byteSteps away e.bytes))

end Quic.TPInt.RISCV64
