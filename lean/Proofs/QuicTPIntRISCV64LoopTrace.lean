import Expected.QuicTPIntRISCV64LoopTrace
import Proofs.QuicTPIntRISCV64ByteTrace
import Proofs.QuicTPIntRISCV64WordTrace

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Vput.RISCV64 (Observation)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private theorem ObservedPath.append {exec s t u l r} (a : ObservedPath exec s l t)
    (b : ObservedPath exec t r u) : ObservedPath exec s (l ++ r) u := by
  induction a with
  | done _ => exact b
  | next first rest ih =>
    exact List.append_assoc _ _ _ ▸ ObservedPath.next first (ih b)

private def byteIndex (stage : Fin 4) (i : Fin 7) : Nat :=
  ([47,79,111,135] : List Nat)[stage.val] + Fin.val i

private theorem byteIndexBound (stage : Fin 4) (i : Fin 7) : byteIndex stage i < sites.length := by
  change byteIndex stage i < 158
  exact (show ∀ j : Fin 4, ∀ k : Fin 7, byteIndex j k < 158 from by decide +kernel) stage i

private abbrev byteSite (stage : Fin 4) (i : Fin 7) := sites[byteIndex stage i]'(byteIndexBound stage i)

private def byteDecoded (i : Fin 7) : instruction :=
  ([.C_BEQZ (9,.Cregidx 4), .LOAD (0,.Regidx 11,.Regidx 15,true,1), .STORE (0,.Regidx 15,.Regidx 10,1),
    .C_ADDI (1,.Regidx 10), .C_ADDI (1,.Regidx 11), .C_ADDI (-1,.Regidx 12),
    .C_J (-8)] : List instruction)[i.val]

private theorem byteDecodes (stage : Fin 4) (i : Fin 7) : (byteSite stage i).decoded = byteDecoded i := by
  rcases stage with ⟨n,bound⟩
  rcases i with ⟨i,ib⟩
  have ns : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  have inds : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases ns with h|h|h|h <;> subst n <;> rcases inds with h|h|h|h|h|h|h <;> subst i <;> rfl

private theorem byteSiteOffset (stage : Fin 4) (i : Fin 7) : (byteSite stage i).offset = byteOffset stage i.val :=
  (show ∀ j : Fin 4, ∀ k : Fin 7, (byteSite j k).offset = byteOffset j k.val from by decide +kernel) stage i

private theorem byteTraceExit (s : RAMMachine) (base : Address) (stage : Fin 4)
    (e : ByteExitEntry s base stage) :
    (observeRetire executeByteCopy).run s = .ok (some [.fetch (bytePC base stage 0)])
      (byteExit s base stage) := by
  obtain ⟨mapping,image⟩ := e.fetch
  have grant : InitialFetchGranules mapping s (bytePC base stage 0)
      (halfword (byteSite stage 0).offset) (halfword ((byteSite stage 0).offset+2)) := by
    rw [byteSiteOffset]
    exact image
  have found := fetch_equal mapping s (bytePC base stage 0) (byteSite stage 0)
    (List.getElem_mem (byteIndexBound stage 0)) e.pc e.even e.zca e.landing grant
  rw [byteDecodes] at found
  have seen : (Quic.Vput.RISCV64.observe (Quic.Vput.RISCV64.expand (byteDecoded 0))).run s =
      .ok [.fetch (bytePC base stage 0)] s := by
    have pc : (get_arch_pc ()).run s = .ok (bytePC base stage 0) s := run_read _ .PC _ e.pc
    unfold Quic.Vput.RISCV64.observe
    simp only [run_bind,pc]
    rfl
  have retired := copy_byte_exit_equal s base stage e
  unfold observeRetire
  simp only [run_bind,found,seen,retired,if_true,run_pure]

private theorem byteTraceLoop (s : RAMMachine) (base : Address) (stage : Fin 4) (v : ByteLoopData)
    (e : ByteLoopEntry s base stage v) :
    ObservedPath executeByteCopy s (byteLoopEvents base stage v)
      (byteExit (byteLoopState s base stage v v.wire.length) base stage) := by
  have partialRun : ∀ n ≤ v.wire.length, ObservedPath executeByteCopy s
      ((List.range n).flatMap (fun j => byteIterationEvents base stage (byteLoopData v j)))
      (byteLoopState s base stage v n) := by
    intro n
    induction n with
    | zero => intro _; exact .done _
    | succ n ih =>
      intro le
      have atN := e.iteration n (by omega)
      have h := byte_trace_equal _ base stage _ atN
      have block : ObservedPath executeByteCopy (byteLoopState s base stage v n)
          (byteIterationEvents base stage (byteLoopData v n)) (byteLoopState s base stage v (n+1)) :=
        .next (h 0) (.next (h 1) (.next (h 2) (.next (h 3) (.next (h 4)
          (.next (h 5) (.next (h 6) (.done _)))))))
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
      exact (ih (by omega)).append block
  have exit := byteTraceExit _ base stage e.done
  exact (partialRun _ (Nat.le_refl _)).append (show ObservedPath executeByteCopy _ [.fetch (bytePC base stage 0)] _
    from .next exit (.done _))

private def wordIndex (stage : Fin 4) (i : Fin 7) : Nat :=
  ([40,72,104,128] : List Nat)[stage.val] + Fin.val i

private theorem wordIndexBound (stage : Fin 4) (i : Fin 7) : wordIndex stage i < sites.length := by
  change wordIndex stage i < 158
  exact (show ∀ j : Fin 4, ∀ k : Fin 7, wordIndex j k < 158 from by decide +kernel) stage i

private abbrev wordSite (stage : Fin 4) (i : Fin 7) := sites[wordIndex stage i]'(wordIndexBound stage i)

private def wordDecoded (i : Fin 7) : instruction :=
  ([.BTYPE (16,.Regidx 14,.Regidx 12,.BLTU), .C_LD (0,.Cregidx 3,.Cregidx 7),
    .C_SD (0,.Cregidx 2,.Cregidx 7), .C_ADDI (8,.Regidx 10), .C_ADDI (8,.Regidx 11),
    .C_ADDI (-8,.Regidx 12), .C_J (-7)] : List instruction)[i.val]

private theorem wordDecodes (stage : Fin 4) (i : Fin 7) : (wordSite stage i).decoded = wordDecoded i := by
  rcases stage with ⟨n,bound⟩
  rcases i with ⟨i,ib⟩
  have ns : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  have inds : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases ns with h|h|h|h <;> subst n <;> rcases inds with h|h|h|h|h|h|h <;> subst i <;> rfl

private theorem siteOffset (stage : Fin 4) (i : Fin 7) : (wordSite stage i).offset = wordOffset stage i.val :=
  (show ∀ j : Fin 4, ∀ k : Fin 7, (wordSite j k).offset = wordOffset j k.val from by decide +kernel) stage i

private theorem wordTraceExit (s : RAMMachine) (base : Address) (stage : Fin 4) (count : Address)
    (e : WordExitEntry s base stage count) :
    (observeRetire executeWordCopy).run s = .ok (some [.fetch (wordPC base stage 0)])
      (wordExit s base stage) := by
  obtain ⟨mapping,image⟩ := e.fetch
  have grant : InitialFetchGranules mapping s (wordPC base stage 0)
      (halfword (wordSite stage 0).offset) (halfword ((wordSite stage 0).offset+2)) := by
    rw [siteOffset]
    exact image
  have found := fetch_equal mapping s (wordPC base stage 0) (wordSite stage 0)
    (List.getElem_mem (wordIndexBound stage 0)) e.pc e.even e.zca e.landing grant
  rw [wordDecodes] at found
  have seen : (Quic.Vput.RISCV64.observe (Quic.Vput.RISCV64.expand (wordDecoded 0))).run s =
      .ok [.fetch (wordPC base stage 0)] s := by
    have pc : (get_arch_pc ()).run s = .ok (wordPC base stage 0) s := run_read _ .PC _ e.pc
    unfold Quic.Vput.RISCV64.observe
    simp only [run_bind,pc]
    rfl
  have retired := copy_word_exit_equal s base stage count e
  unfold observeRetire
  simp only [run_bind,found,seen,retired,if_true,run_pure]

private theorem wordTraceLoop (s : RAMMachine) (base : Address) (stage : Fin 4) (v : WordLoopData)
    (e : WordLoopEntry s base stage v) :
    ObservedPath executeWordCopy s (wordLoopEvents base stage v)
      (wordExit (wordLoopState s base stage v v.chunks.length) base stage) := by
  have partialRun : ∀ n ≤ v.chunks.length, ObservedPath executeWordCopy s
      ((List.range n).flatMap (fun j => wordIterationEvents base stage (wordLoopData v j)))
      (wordLoopState s base stage v n) := by
    intro n
    induction n with
    | zero => intro _; exact .done _
    | succ n ih =>
      intro le
      have atN := e.iteration n (by omega)
      have h := word_trace_equal _ base stage _ atN
      have block : ObservedPath executeWordCopy (wordLoopState s base stage v n)
          (wordIterationEvents base stage (wordLoopData v n)) (wordLoopState s base stage v (n+1)) :=
        .next (h 0) (.next (h 1) (.next (h 2) (.next (h 3) (.next (h 4)
          (.next (h 5) (.next (h 6) (.done _)))))))
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
      exact (ih (by omega)).append block
  have exit := wordTraceExit _ base stage _ e.done
  exact (partialRun _ (Nat.le_refl _)).append (show ObservedPath executeWordCopy _ [.fetch (wordPC base stage 0)] _
    from .next exit (.done _))

theorem loop_trace_equal : LoopTraceExpected := ⟨byteTraceLoop,wordTraceLoop⟩

end Quic.TPInt.RISCV64
