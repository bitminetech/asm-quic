import Proofs.QuicDerWrapARM64Run
import Std.Tactic.BVDecide

namespace Quic.DerWrap.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
set_option linter.unusedSimpArgs false

theorem loopTraceRange (base src dest : Word) (n : Nat) :
    loopTrace base src dest n =
      (List.range n).flatMap (fun i => byteTrace base (atOffset src i) (atOffset dest i)) := by
  induction n generalizing src dest with
  | zero => rfl
  | succ n ih =>
    rw [loopTrace, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, ih]
    have shift (a : Word) (i : Nat) : atOffset (a + 1) i = atOffset a (i + 1) := by
      simpa [atOffset, Nat.add_comm] using offset_add a 1 i
    simp [atOffset, Function.comp_def, shift, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm]
    congr 1
    funext i
    congr 1 <;> ac_rfl

def Scoped (os : OS) (k : Public) (e : Access) : Prop :=
  Safe os.profile 120 k e ∧ (∃ i < words.length, e.pc = site k.entry i) ∧ e.width = 4

private theorem codeFits (os : OS) (geom : Geometry os.profile 120 k) (i : Nat) (hi : i < 30) :
    Within (codeRegion 120 k) (site k.entry i) 4 := by
  have valid := geom.validReads (codeRegion 120 k) (by simp [reads])
  change Within (codeRegion 120 k) (atOffset (codeRegion 120 k).base (4*i)) 4
  apply within_offset valid
  · change 4*i < 120
    omega
  · change 4*i + 4 ≤ 120
    omega

private theorem baseFits (r : Region) : Within r r.base r.size := ⟨Nat.le_refl _, Nat.le_refl _⟩

private theorem plainScope (os : OS) (geom : Geometry os.profile 120 k) (i : Nat) (hi : i < 30) :
    Scoped os k (plain k.entry i) := by
  refine ⟨?_, ⟨i,hi,rfl⟩, rfl⟩
  unfold Safe
  refine ⟨by change 0 < 4; decide, codeFits os geom i hi, ?_, ?_⟩ <;>
    (intro a w h; cases h)

private theorem readScope (os : OS) (geom : Geometry os.profile 120 k) (i : Nat) (hi : i < 30)
    (permit : Within (inputRegion k) a w ∨ Within (argsRegion k) a w ∨ Within (stackRegion os.profile k) a w) :
    Scoped os k (readEvent k.entry i a w) := by
  refine ⟨?_, ⟨i,hi,rfl⟩, rfl⟩
  unfold Safe
  refine ⟨by change 0 < 4; decide, codeFits os geom i hi, ?_, ?_⟩
  · intro p n eq
    cases eq
    exact permit
  · intro p n eq
    cases eq

private theorem writeScope (os : OS) (geom : Geometry os.profile 120 k) (i : Nat) (hi : i < 30)
    (permit : Within (outputRegion k) a w ∨ Within (writtenRegion k) a w) :
    Scoped os k (writeEvent k.entry i a w) := by
  refine ⟨?_, ⟨i,hi,rfl⟩, rfl⟩
  unfold Safe
  refine ⟨by change 0 < 4; decide, codeFits os geom i hi, ?_, ?_⟩
  · intro p n eq
    cases eq
  · intro p n eq
    cases eq
    exact permit


private theorem inputScope (os : OS) (geom : Geometry os.profile 120 k) (i : Nat) (hi : i < k.count) :
    Within (inputRegion k) (atOffset (input k) i) 1 :=
  within_offset (input_valid geom) hi (by change i + 1 ≤ k.count; omega)

private theorem outputScope (os : OS) (geom : Geometry os.profile 120 k) (i : Nat) (hi : i < size k) :
    Within (outputRegion k) (atOffset (output k) i) 1 :=
  within_offset (output_valid geom) hi (by change i + 1 ≤ size k; omega)

private theorem argsScope (os : OS) (geom : Geometry os.profile 120 k) (i w : Nat)
    (hi : i < 32) (hw : i + w ≤ 32) : Within (argsRegion k) (atOffset k.args i) w :=
  within_offset (geom.validReads _ (by simp [reads])) hi hw

private theorem loopScoped (os : OS) (geom : Geometry os.profile 120 k) :
    ∀ e ∈ loopTrace k.entry (input k) (atOffset (output k) (headerSize k.count)) k.count,
      Scoped os k e := by
  intro e member
  rw [loopTraceRange, List.mem_flatMap] at member
  obtain ⟨i, member, he⟩ := member
  have hi := List.mem_range.mp member
  simp only [byteTrace, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact readScope os geom 24 (by decide) (.inl (inputScope os geom i hi))
  · apply writeScope os geom 25 (by decide)
    left
    rw [offset_add]
    exact outputScope os geom _ (by unfold size; omega)
  · exact plainScope os geom 26 (by decide)
  · exact plainScope os geom 27 (by decide)

private theorem argumentsScoped (os : OS) (geom : Geometry os.profile 120 k) :
    ∀ e ∈ argumentsTrace k.entry k.args, Scoped os k e := by
  intro e member
  simp only [argumentsTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact readScope os geom 0 (by decide) (.inr (.inl (argsScope os geom 16 8 (by decide) (by decide))))
  · exact plainScope os geom 1 (by decide)
  · exact readScope os geom 2 (by decide) (.inr (.inl (argsScope os geom 24 8 (by decide) (by decide))))
  · exact plainScope os geom 3 (by decide)
  · exact readScope os geom 4 (by decide) (.inr (.inl (argsScope os geom 8 8 (by decide) (by decide))))
  · apply readScope os geom 5 (by decide)
    right; left
    simpa [atOffset] using argsScope os geom 0 1 (by decide) (by decide)
  · exact plainScope os geom 6 (by decide)

private theorem headerScoped (os : OS) (geom : Geometry os.profile 120 k) :
    ∀ e ∈ headerTrace k.entry (output k) k.count, Scoped os k e := by
  have positive := headerSize_pos k.count
  have sizeEq : size k = headerSize k.count + k.count := rfl
  have zeroScope : Scoped os k (writeEvent k.entry 7 (output k) 1) :=
    writeScope os geom 7 (by decide) (.inl (by
      simpa [atOffset] using outputScope os geom 0 (by omega)))
  have endScope : Scoped os k (writeEvent k.entry 19 (atOffset (output k) (headerSize k.count - 1)) 1) :=
    writeScope os geom 19 (by decide) (.inl (outputScope os geom _ (by omega)))
  intro e he
  by_cases h : k.count < 128
  · simp only [headerTrace, if_pos h, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact zeroScope
    · exact plainScope os geom 8 (by decide)
    · exact plainScope os geom 9 (by decide)
    · exact endScope
  · by_cases h' : k.count < 256
    · simp only [headerTrace, if_neg h, if_pos h', List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact zeroScope
      · exact plainScope os geom 8 (by decide)
      · exact plainScope os geom 9 (by decide)
      · exact plainScope os geom 10 (by decide)
      · exact plainScope os geom 11 (by decide)
      · exact plainScope os geom 17 (by decide)
      · exact writeScope os geom 18 (by decide) (.inl (outputScope os geom 1 (by omega)))
      · exact endScope
    · simp only [headerTrace, if_neg h, if_neg h', List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact zeroScope
      · exact plainScope os geom 8 (by decide)
      · exact plainScope os geom 9 (by decide)
      · exact plainScope os geom 10 (by decide)
      · exact plainScope os geom 11 (by decide)
      · exact plainScope os geom 12 (by decide)
      · exact writeScope os geom 13 (by decide) (.inl (outputScope os geom 1 (by omega)))
      · exact plainScope os geom 14 (by decide)
      · exact writeScope os geom 15 (by decide) (.inl (outputScope os geom 2 (by omega)))
      · exact plainScope os geom 16 (by decide)
      · exact endScope

private theorem traceInScope (os : OS) (geom : Geometry os.profile 120 k) :
    ∀ e ∈ trace k, Scoped os k e := by
  intro e he
  simp only [trace, List.mem_append, countTrace, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((((ha | hh) | (rfl | rfl | rfl | rfl)) | hl) | (rfl | rfl))
  · exact argumentsScoped os geom e ha
  · exact headerScoped os geom e hh
  · exact plainScope os geom 20 (by decide)
  · exact plainScope os geom 21 (by decide)
  · exact writeScope os geom 22 (by decide) (.inr (baseFits _))
  · exact plainScope os geom 23 (by decide)
  · exact loopScoped os geom e hl
  · exact plainScope os geom 28 (by decide)
  · exact plainScope os geom 29 (by decide)

private theorem traceLength (os : OS) (k : Public) :
    (trace k).length ≤ workBound os.profile k.count := by
  by_cases short : k.count < 128 <;> by_cases single : k.count < 256 <;>
    cases os <;> simp [trace, argumentsTrace, headerTrace, countTrace, loopTraceLength,
      workBound, OS.profile, short, single] <;> omega

private theorem stateExtensionality (a b : State)
    (cpu : a.cpu = b.cpu) (src : a.sourceExtent = b.sourceExtent)
    (dst : a.destinationExtent = b.destinationExtent) (outside : a.outside = b.outside) : a = b := by
  cases a
  cases b
  exact State.mk.injEq .. |>.mpr ⟨cpu, src, dst, outside⟩

private theorem outcome (entry : Loaded os l s) (run : (machine os).run l s es t) :
    ∃ ex : Execution os l s, es = trace (key l s) ∧ t = ex.terminal := by
  obtain ⟨ex⟩ := execute entry
  rcases deterministic run.1 ex.run.1 with ⟨traceEq, cpuEq⟩
  have outer : t = ex.terminal := stateExtensionality t ex.terminal cpuEq
    (run.2.1.trans ex.run.2.1.symm) (run.2.2.1.trans ex.run.2.2.1.symm)
    (run.2.2.2.trans ex.run.2.2.2.symm)
  exact ⟨ex, traceEq, outer⟩

private theorem allRuns (os : OS) : Across (machine os) (Facts (machine os)) := by
  intro l s es t entry run
  obtain ⟨result, rfl, rfl⟩ := outcome entry run
  have scope := traceInScope os entry.geometry
  exact ⟨result.status, result.result, result.frame, result.abi, entry.borrowed,
    fun e he => (scope e he).1, traceLength os _, fun e he =>
      let h := (scope e he).2
      ⟨h.2, h.1⟩⟩

private theorem baseline (os : OS) : Baseline.Equal (requirements (machine os)) := by
  apply completed
  · intro load
    rw [load.callIdentity, load.entryIdentity, ← load.linkedTarget]
    ac_rfl
  · intro l s entry
    obtain ⟨ex⟩ := execute entry
    exact ⟨_, ex.terminal, ex.run⟩
  · exact allRuns os
  · intro l l' s s' es es' t t' entry entry' run run' publicEq
    obtain ⟨_, h, _⟩ := outcome entry run
    obtain ⟨_, h', _⟩ := outcome entry' run'
    rw [h, h']
    exact congrArg trace publicEq

theorem linux_equal : LinuxExpected := baseline .linux
theorem macos_equal : MacosExpected := baseline .macos
theorem windows_equal : WindowsExpected := baseline .windows

end Quic.DerWrap.ARM64
