import Proofs.QuicDerWrapX86_64Run
import Std.Tactic.BVDecide

namespace Quic.DerWrap.X86_64

open X86 Quic.Baseline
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
  Safe os.profile 111 k e ∧ (machine os).ordinary k.entry e

private theorem scope (os : OS) (geom : Geometry os.profile 111 k)
    (i w : Nat) (hi : i < 111) (hw : i + w ≤ 111) (pos : 0 < w)
    (member : i ∈ offsets) (len : w = width i)
    (r wr : Option (Val × Nat))
    (read : ∀ a n, r = some (a,n) →
      Within (inputRegion k) a n ∨ Within (argsRegion k) a n ∨ Within (stackRegion os.profile k) a n)
    (write : ∀ a n, wr = some (a,n) → Within (outputRegion k) a n ∨ Within (writtenRegion k) a n) :
    Scoped os k ⟨atOffset k.entry i,w,r,wr⟩ :=
  ⟨⟨pos, within_offset (geom.validReads (codeRegion 111 k) (by simp [reads])) hi hw, read, write⟩,
    ⟨i,member,rfl,len⟩⟩

private theorem plainScope (os : OS) (g : Geometry os.profile 111 k) (i w : Nat)
    (hi : i < 111) (hw : i+w ≤ 111) (pos : 0 < w) (member : i ∈ offsets) (len : w = width i) :
    Scoped os k (plain k.entry i w) :=
  scope os g i w hi hw pos member len none none (fun _ _ h => by cases h) (fun _ _ h => by cases h)

private theorem readScope (os : OS) (g : Geometry os.profile 111 k) (i w : Nat)
    (hi : i < 111) (hw : i+w ≤ 111) (pos : 0 < w) (member : i ∈ offsets) (len : w = width i)
    (permit : Within (inputRegion k) a n ∨ Within (argsRegion k) a n ∨ Within (stackRegion os.profile k) a n) :
    Scoped os k (readAt k.entry i w a n) :=
  scope os g i w hi hw pos member len (some (a,n)) none
    (fun _ _ h => by cases h; exact permit) (fun _ _ h => by cases h)

private theorem writeScope (os : OS) (g : Geometry os.profile 111 k) (i w : Nat)
    (hi : i < 111) (hw : i+w ≤ 111) (pos : 0 < w) (member : i ∈ offsets) (len : w = width i)
    (permit : Within (outputRegion k) a n ∨ Within (writtenRegion k) a n) :
    Scoped os k (writeAt k.entry i w a n) :=
  scope os g i w hi hw pos member len none (some (a,n))
    (fun _ _ h => by cases h) (fun _ _ h => by cases h; exact permit)

private theorem inputScope (os : OS) (geom : Geometry os.profile 111 k) (i : Nat) (hi : i < k.count) :
    Within (inputRegion k) (atOffset (input k) i) 1 :=
  within_offset (input_valid geom) hi (by change i + 1 ≤ k.count; omega)

private theorem outputScope (os : OS) (geom : Geometry os.profile 111 k) (i : Nat) (hi : i < size k) :
    Within (outputRegion k) (atOffset (output k) i) 1 :=
  within_offset (output_valid geom) hi (by change i + 1 ≤ size k; omega)

private theorem argsScope (os : OS) (geom : Geometry os.profile 111 k) (i w : Nat)
    (hi : i < 32) (hw : i + w ≤ 32) : Within (argsRegion k) (atOffset k.args i) w :=
  within_offset (geom.validReads _ (by simp [reads])) hi hw

private theorem loopScoped (os : OS) (geom : Geometry os.profile 111 k) :
    ∀ e ∈ loopTrace k.entry (input k) (atOffset (output k) (headerSize k.count)) k.count,
      Scoped os k e := by
  intro e member
  rw [loopTraceRange, List.mem_flatMap] at member
  obtain ⟨i, member, he⟩ := member
  have hi := List.mem_range.mp member
  simp only [byteTrace, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact readScope os geom 91 3 (by decide) (by decide) (by decide) (by decide) rfl (.inl (inputScope os geom i hi))
  · apply writeScope os geom 94 3 (by decide) (by decide) (by decide) (by decide) rfl
    left
    rw [offset_add]
    exact outputScope os geom _ (by unfold size; omega)
  · exact plainScope os geom 97 3 (by decide) (by decide) (by decide) (by decide) rfl
  · exact plainScope os geom 100 3 (by decide) (by decide) (by decide) (by decide) rfl
  · exact plainScope os geom 103 3 (by decide) (by decide) (by decide) (by decide) rfl
  · exact plainScope os geom 106 2 (by decide) (by decide) (by decide) (by decide) rfl

private theorem argumentsScoped (os : OS) (geom : Geometry os.profile 111 k) :
    ∀ e ∈ argumentsTrace k.entry k.args, Scoped os k e := by
  intro e member
  simp only [argumentsTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · apply readScope os geom 0 4 (by decide) (by decide) (by decide) (by decide) rfl
    right; left
    simpa [atOffset] using argsScope os geom 16 8 (by decide) (by decide)
  · apply readScope os geom 4 4 (by decide) (by decide) (by decide) (by decide) rfl
    right; left
    simpa [atOffset] using argsScope os geom 24 8 (by decide) (by decide)
  · apply readScope os geom 8 4 (by decide) (by decide) (by decide) (by decide) rfl
    right; left
    simpa [atOffset] using argsScope os geom 8 8 (by decide) (by decide)
  · apply readScope os geom 12 3 (by decide) (by decide) (by decide) (by decide) rfl
    right; left
    simpa [atOffset] using argsScope os geom 0 1 (by decide) (by decide)

private theorem headerScoped (os : OS) (geom : Geometry os.profile 111 k) :
    ∀ e ∈ headerTrace k.entry (output k) k.count, Scoped os k e := by
  have positive := headerSize_pos k.count
  have sizeEq : size k = headerSize k.count + k.count := rfl
  have start : Scoped os k (writeAt k.entry 15 3 (output k) 1) :=
    writeScope os geom 15 3 (by decide) (by decide) (by decide) (by decide) rfl (.inl (by simpa [atOffset] using outputScope os geom 0 (by omega)))
  have finish : Scoped os k (writeAt k.entry 68 3 (atOffset (output k) (headerSize k.count - 1)) 1) :=
    writeScope os geom 68 3 (by decide) (by decide) (by decide) (by decide) rfl (.inl (outputScope os geom _ (by omega)))
  intro e he
  by_cases sh : k.count < 128
  · simp only [headerTrace, lengthTrace, if_pos sh, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact start
    · exact plainScope os geom 18 3 (by decide) (by decide) (by decide) (by decide) rfl
    · exact plainScope os geom 21 3 (by decide) (by decide) (by decide) (by decide) rfl
    · exact plainScope os geom 24 7 (by decide) (by decide) (by decide) (by decide) rfl
    · exact plainScope os geom 31 2 (by decide) (by decide) (by decide) (by decide) rfl
    · exact finish
    · exact plainScope os geom 71 3 (by decide) (by decide) (by decide) (by decide) rfl
    · exact plainScope os geom 74 3 (by decide) (by decide) (by decide) (by decide) rfl
    · exact plainScope os geom 77 3 (by decide) (by decide) (by decide) (by decide) rfl
    · exact plainScope os geom 80 3 (by decide) (by decide) (by decide) (by decide) rfl
  · by_cases one : k.count < 256
    · simp only [headerTrace, lengthTrace, mediumTrace, if_neg sh, if_pos one, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact start
      · exact plainScope os geom 18 3 (by decide) (by decide) (by decide) (by decide) rfl
      · exact plainScope os geom 21 3 (by decide) (by decide) (by decide) (by decide) rfl
      · exact plainScope os geom 24 7 (by decide) (by decide) (by decide) (by decide) rfl
      · exact plainScope os geom 31 2 (by decide) (by decide) (by decide) (by decide) rfl
      · exact plainScope os geom 33 7 (by decide) (by decide) (by decide) (by decide) rfl
      · exact plainScope os geom 40 2 (by decide) (by decide) (by decide) (by decide) rfl
      · apply writeScope os geom 62 3 (by decide) (by decide) (by decide) (by decide) rfl
        left
        have small : 1 < size k := by unfold size headerSize; simp [sh, one]; omega
        simpa [atOffset, BitVec.add_assoc] using outputScope os geom 1 small
      · exact plainScope os geom 65 3 (by decide) (by decide) (by decide) (by decide) rfl
      · exact finish
      · exact plainScope os geom 71 3 (by decide) (by decide) (by decide) (by decide) rfl
      · exact plainScope os geom 74 3 (by decide) (by decide) (by decide) (by decide) rfl
      · exact plainScope os geom 77 3 (by decide) (by decide) (by decide) (by decide) rfl
      · exact plainScope os geom 80 3 (by decide) (by decide) (by decide) (by decide) rfl
    · simp only [headerTrace, lengthTrace, longTrace, if_neg sh, if_neg one, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact start
      · exact plainScope os geom 18 3 (by decide) (by decide) (by decide) (by decide) rfl
      · exact plainScope os geom 21 3 (by decide) (by decide) (by decide) (by decide) rfl
      · exact plainScope os geom 24 7 (by decide) (by decide) (by decide) (by decide) rfl
      · exact plainScope os geom 31 2 (by decide) (by decide) (by decide) (by decide) rfl
      · exact plainScope os geom 33 7 (by decide) (by decide) (by decide) (by decide) rfl
      · exact plainScope os geom 40 2 (by decide) (by decide) (by decide) (by decide) rfl
      · apply writeScope os geom 42 3 (by decide) (by decide) (by decide) (by decide) rfl
        left
        have small : 1 < size k := by unfold size headerSize; simp [sh, one]; omega
        simpa [atOffset, BitVec.add_assoc] using outputScope os geom 1 small
      · exact plainScope os geom 45 3 (by decide) (by decide) (by decide) (by decide) rfl
      · exact plainScope os geom 48 4 (by decide) (by decide) (by decide) (by decide) rfl
      · apply writeScope os geom 52 4 (by decide) (by decide) (by decide) (by decide) rfl
        left
        have small : 2 < size k := by unfold size headerSize; simp [sh, one]; omega
        simpa [atOffset, BitVec.add_assoc] using outputScope os geom 2 small
      · exact plainScope os geom 56 4 (by decide) (by decide) (by decide) (by decide) rfl
      · exact plainScope os geom 60 2 (by decide) (by decide) (by decide) (by decide) rfl
      · exact finish
      · exact plainScope os geom 71 3 (by decide) (by decide) (by decide) (by decide) rfl
      · exact plainScope os geom 74 3 (by decide) (by decide) (by decide) (by decide) rfl
      · exact plainScope os geom 77 3 (by decide) (by decide) (by decide) (by decide) rfl
      · exact plainScope os geom 80 3 (by decide) (by decide) (by decide) (by decide) rfl

private theorem traceInScope (os : OS) (geom : Geometry os.profile 111 k) :
    ∀ e ∈ trace k, Scoped os k e := by
  intro e he
  simp only [trace, List.mem_append, publicationTrace, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((((ha | hh) | (rfl | rfl | rfl)) | hl) | (rfl | rfl))
  · exact argumentsScoped os geom e ha
  · exact headerScoped os geom e hh
  · exact writeScope os geom 83 3 (by decide) (by decide) (by decide) (by decide) rfl (.inr ⟨Nat.le_refl _, Nat.le_refl _⟩)
  · exact plainScope os geom 86 3 (by decide) (by decide) (by decide) (by decide) rfl
  · exact plainScope os geom 89 2 (by decide) (by decide) (by decide) (by decide) rfl
  · exact loopScoped os geom e hl
  · exact plainScope os geom 108 2 (by decide) (by decide) (by decide) (by decide) rfl
  · apply readScope os geom 110 1 (by decide) (by decide) (by decide) (by decide) rfl
    right; right
    cases os <;> exact ⟨Nat.le_refl _, Nat.le_refl _⟩

private theorem traceLength (os : OS) (k : Public) :
    (trace k).length ≤ workBound os.profile k.count := by
  by_cases sh : k.count < 128 <;> by_cases one : k.count < 256 <;>
    cases os <;> simp [trace, argumentsTrace, headerTrace, lengthTrace, mediumTrace, longTrace,
      publicationTrace, loopTraceLength, workBound, OS.profile, sh, one] <;> omega

private theorem outcome (entry : Loaded os l s) (run : (machine os).run l s es t) :
    ∃ ex : Execution os l s, es = trace (key l s) ∧ t = ex.terminal := by
  obtain ⟨ex⟩ := execute entry
  obtain ⟨sameTrace, sameState⟩ := deterministic run ex.run
  exact ⟨ex, sameTrace, sameState⟩

private theorem allRuns (os : OS) : Across (machine os) (Facts (machine os)) := by
  intro l s es t entry run
  obtain ⟨result, rfl, rfl⟩ := outcome entry run
  have scope := traceInScope os entry.geometry
  exact ⟨result.status, result.result, result.frame, result.abi, entry.borrowed,
    fun e he => (scope e he).1, traceLength os _, fun e he => (scope e he).2⟩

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

end Quic.DerWrap.X86_64
