import Proofs.QuicCertMessageX86_64Run

namespace Quic.CertMessage.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {os : OS} {k : Public}

def Scoped (os : OS) (k : Public) (e : Access) : Prop :=
  Safe os.profile 173 k e ∧ (machine os).ordinary k.entry e

private theorem registered (i : Fin 49) :
    offsets[i.val]! ∈ offsets ∧ (selected i.val).len = width offsets[i.val]! ∧
      0 < (selected i.val).len ∧ offsets[i.val]! + (selected i.val).len ≤ 173 :=
  (by decide +kernel : ∀ j : Fin 49, offsets[j.val]! ∈ offsets ∧
      (selected j.val).len = width offsets[j.val]! ∧ 0 < (selected j.val).len ∧
      offsets[j.val]! + (selected j.val).len ≤ 173) i

private theorem codeFits (geom : Geometry os.profile 173 k) (i : Nat) (hi : i < 49) :
    Within (codeRegion 173 k) (site k.entry i) (selected i).len := by
  have valid := geom.validReads (codeRegion 173 k) (by simp [reads])
  have reg := registered ⟨i, hi⟩
  change Within (codeRegion 173 k) (atOffset (codeRegion 173 k).base offsets[i]!) (selected i).len
  have positive : 0 < (selected i).len := reg.2.2.1
  have bounded : offsets[i]! + (selected i).len ≤ 173 := reg.2.2.2
  exact within_offset valid (by change offsets[i]! < 173; omega) bounded

private theorem ordinary (i : Nat) (hi : i < 49) (e : Access)
    (pc : e.pc = site k.entry i) (w : e.width = (selected i).len) :
    (machine os).ordinary k.entry e := by
  have reg := registered ⟨i, hi⟩
  exact ⟨offsets[i]!, reg.1, pc, w.trans reg.2.1⟩

private theorem plainScope (geom : Geometry os.profile 173 k) (i : Nat) (hi : i < 49) :
    Scoped os k (bare k.entry i).2 := by
  refine ⟨⟨(registered ⟨i,hi⟩).2.2.1, codeFits geom i hi, ?_, ?_⟩, ordinary i hi _ rfl rfl⟩ <;>
    (intro a w h; cases h)

private theorem readScope (geom : Geometry os.profile 173 k) (i : Nat) (hi : i < 49)
    (permit : Within (inputRegion k) a w ∨ Within (argsRegion k) a w ∨ Within (stackRegion os.profile k) a w) :
    Scoped os k (reading k.entry i a w).2 := by
  refine ⟨⟨(registered ⟨i,hi⟩).2.2.1, codeFits geom i hi, ?_, ?_⟩, ordinary i hi _ rfl rfl⟩
  · intro p n eq
    cases eq
    exact permit
  · intro p n eq
    cases eq

private theorem writeScope (geom : Geometry os.profile 173 k) (i : Nat) (hi : i < 49)
    (permit : Within (outputRegion k) a w ∨ Within (writtenRegion k) a w) :
    Scoped os k (writing k.entry i a w).2 := by
  refine ⟨⟨(registered ⟨i,hi⟩).2.2.1, codeFits geom i hi, ?_, ?_⟩, ordinary i hi _ rfl rfl⟩
  · intro p n eq
    cases eq
  · intro p n eq
    cases eq
    exact permit

private theorem writtenFits (k : Public) : Within (writtenRegion k) k.written 8 := ⟨Nat.le_refl _, Nat.le_refl _⟩

private theorem stackFits (os : OS) (k : Public) : Within (stackRegion os.profile k) k.sp 8 := by
  cases os <;> exact ⟨Nat.le_refl _, Nat.le_refl _⟩

private theorem argsScope (geom : Geometry os.profile 173 k) (i : Nat)
    (hi : i + 8 ≤ 32) : Within (argsRegion k) (atOffset k.args i) 8 :=
  within_offset (geom.validReads _ (by simp [reads])) (by change i < 32; omega) hi

private theorem outputScope (geom : Geometry os.profile 173 k) (ok : successful k)
    (i : Nat) (hi : i < size k) : Within (outputRegion k) (atOffset (output k) i) 1 :=
  within_offset (output_valid geom ok) (by rwa [output_size ok])
    (by rw [output_size ok]; omega)

private theorem inputScope (geom : Geometry os.profile 173 k) (ok : successful k)
    (i : Nat) (hi : i < k.count) : Within (inputRegion k) (atOffset (input k) i) 1 :=
  within_offset (input_valid geom ok) (by rwa [input_size ok])
    (by rw [input_size ok]; omega)

private theorem validationScope (geom : Geometry os.profile 173 k) :
    ∀ e ∈ headTrace k, Scoped os k e := by
  intro e h
  obtain ⟨row, member, rfl⟩ := List.mem_map.mp h
  unfold validation at member
  dsimp only at member
  repeat' split at member
  all_goals simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals repeat' (first | subst row | rcases member with member | member)
  all_goals first
    | exact plainScope geom _ (by decide)
    | exact readScope geom _ (by decide) (Or.inr (Or.inl (argsScope geom _ (by decide))))

private theorem headScope (geom : Geometry os.profile 173 k) (ok : successful k) :
    ∀ e ∈ (headerRows k.entry (output k)).map Prod.snd, Scoped os k e := by
  intro e h
  obtain ⟨row, member, rfl⟩ := List.mem_map.mp h
  simp only [headerRows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst row
  all_goals first
    | exact plainScope geom _ (by decide)
    | exact writeScope geom _ (by decide) (Or.inl (outputScope geom ok _ (by unfold size messageSize; omega)))

private theorem loopTraceRange (base src dest : Val) (n : Nat) :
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

private theorem loopScope (geom : Geometry os.profile 173 k) (ok : successful k) :
    ∀ e ∈ loopTrace k.entry (input k) (atOffset (output k) 11) k.count, Scoped os k e := by
  intro e h
  rw [loopTraceRange, List.mem_flatMap] at h
  obtain ⟨i, hi, h⟩ := h
  have size := List.mem_range.mp hi
  simp only [byteTrace, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact readScope geom 34 (by decide) (Or.inl (inputScope geom ok i size))
  · apply writeScope geom 35 (by decide)
    left
    rw [offset_add]
    exact outputScope geom ok _ (by unfold CertMessage.size messageSize; omega)
  · exact plainScope geom 36 (by decide)
  · exact plainScope geom 37 (by decide)
  · exact plainScope geom 38 (by decide)
  · exact plainScope geom 39 (by decide)

private theorem tailScope (geom : Geometry os.profile 173 k) (ok : successful k) :
    ∀ e ∈ (tailRows k.entry (atOffset (output k) (11+k.count)) k.written k.sp).map Prod.snd,
      Scoped os k e := by
  intro e h
  obtain ⟨row, member, rfl⟩ := List.mem_map.mp h
  simp only [tailRows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h <;> subst row
  · apply writeScope geom 40 (by decide)
    left
    rw [offset_add]
    exact outputScope geom ok _ (by unfold size messageSize; omega)
  · apply writeScope geom 41 (by decide)
    left
    rw [offset_add]
    exact outputScope geom ok _ (by unfold size messageSize; omega)
  · exact writeScope geom 42 (by decide) (Or.inr (writtenFits k))
  · exact plainScope geom 43 (by decide)
  · exact readScope geom 44 (by decide) (Or.inr (Or.inr (stackFits os k)))

private theorem failureScope (geom : Geometry os.profile 173 k) :
    ∀ e ∈ (failureRows k.entry k.sp (expectedStatus k)).map Prod.snd, Scoped os k e := by
  intro e h
  obtain ⟨row, member, rfl⟩ := List.mem_map.mp h
  unfold failureRows at member
  split at member <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at member <;>
    rcases member with h | h <;> subst row
  all_goals first
    | exact plainScope geom _ (by decide)
    | exact readScope geom _ (by decide) (Or.inr (Or.inr (stackFits os k)))

private theorem traceScope (geom : Geometry os.profile 173 k) :
    ∀ e ∈ trace k, Scoped os k e := by
  intro e h
  rcases List.mem_append.mp h with h | h
  · exact validationScope geom e h
  · by_cases ok : successful k
    · rw [if_pos ok] at h
      rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact headScope geom ok e h
        · exact loopScope geom ok e h
      · exact tailScope geom ok e h
    · rw [if_neg ok] at h
      exact failureScope geom e h

private theorem noWritesOnFailure (k : Public) (bad : ¬ successful k) :
    ∀ e ∈ trace k, e.write = none := by
  intro e h
  simp only [trace, if_neg bad, List.mem_append] at h
  rcases h with h | h
  · exact validationNoWrite k e h
  · obtain ⟨row, member, rfl⟩ := List.mem_map.mp h
    unfold failureRows at member
    split at member <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at member <;>
      rcases member with h | h <;> subst row <;> rfl

private theorem validationLength (k : Public) : (headTrace k).length ≤ 15 := by
  unfold headTrace validation
  dsimp only
  repeat' split
  all_goals simp

private theorem traceLength (os : OS) (k : Public) :
    (trace k).length ≤ workBound os.profile k.count := by
  have short := validationLength k
  unfold trace
  split
  · cases os <;> simp [workBound, OS.profile, loopTraceLength, headerRows, tailRows] <;> omega
  · unfold failureRows
    split <;> cases os <;> simp [workBound, OS.profile] <;> omega

private theorem outcome (entry : Loaded os l s) (run : (machine os).run l s es t) :
    ∃ ex : Execution os l s, es = trace (key l s) ∧ t = ex.terminal := by
  obtain ⟨ex⟩ := execute entry
  obtain ⟨sameTrace, sameState⟩ := deterministic run ex.run
  exact ⟨ex, sameTrace, sameState⟩

private theorem allRuns (os : OS) : Across (machine os) (Facts (machine os)) := by
  intro l s es t entry run
  obtain ⟨result, rfl, rfl⟩ := outcome entry run
  have scope := traceScope entry.geometry
  refine ⟨result.status, result.result, result.frame, result.abi, entry.borrowed,
    fun e he => (scope e he).1, traceLength os _, fun e he => (scope e he).2, ?_, ?_⟩
  · intro h
    have bad : ¬ successful (key l s) := fun ok => h (result.status.trans (by rw [ok]; rfl))
    exact congrArg Mem.read (result.rollback bad)
  · intro h
    have bad : ¬ successful (key l s) := fun ok => h (result.status.trans (by rw [ok]; rfl))
    exact noWritesOnFailure _ bad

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
    change key l s = key l' s' at publicEq
    rw [h, h', publicEq]

theorem linux_equal : LinuxExpected := baseline .linux
theorem macos_equal : MacosExpected := baseline .macos
theorem windows_equal : WindowsExpected := baseline .windows

end Quic.CertMessage.X86_64
