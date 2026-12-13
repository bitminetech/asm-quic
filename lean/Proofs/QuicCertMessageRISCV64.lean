import Proofs.QuicCertMessageRISCV64Run

noncomputable section
namespace Quic.CertMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Quic.Baseline (Equal)
set_option maxRecDepth 100000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

def Scoped (k : Public) (e : Access) : Prop :=
  Safe .linuxRV 184 k e ∧ machine.ordinary k.entry e

private theorem registered (i : Nat) (hi : i ∈ sites) :
    (expandedAt i).get!.1 = 4 := by
  rw [sites_literal] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem codeFits (geom : Geometry .linuxRV 184 k) (i : Nat) (hi : i ∈ sites) :
    Within (codeRegion 184 k) (address k.entry i) (expandedAt i).get!.1 := by
  have valid := geom.validReads (codeRegion 184 k) (by simp [reads])
  have fit := (fetch_extent i hi).2
  change i + 4 ≤ 184 at fit
  rw [registered i hi]
  exact within_offset valid (by change i < 184; omega) fit

private theorem plainScope (geom : Geometry .linuxRV 184 k) (i : Nat) (hi : i ∈ sites) :
    Scoped k (event k.entry i) := by
  refine ⟨⟨by rw [show (event k.entry i).width = (expandedAt i).get!.1 from rfl, registered i hi]; decide,
    codeFits geom i hi, ?_, ?_⟩, i, hi, rfl, rfl⟩ <;> (intro a w h; cases h)

private theorem readScope (geom : Geometry .linuxRV 184 k) (i : Nat) (hi : i ∈ sites)
    (permit : Within (inputRegion k) a w ∨ Within (argsRegion k) a w) :
    Scoped k (readAt k.entry i a w) := by
  refine ⟨⟨by rw [show (readAt k.entry i a w).width = (expandedAt i).get!.1 from rfl, registered i hi]; decide,
    codeFits geom i hi, ?_, ?_⟩, i, hi, rfl, rfl⟩
  · intro p n same
    cases same
    exact permit.elim Or.inl (fun h => Or.inr (Or.inl h))
  · intro p n same
    cases same

private theorem writeScope (geom : Geometry .linuxRV 184 k) (i : Nat) (hi : i ∈ sites)
    (permit : Within (outputRegion k) a w ∨ Within (writtenRegion k) a w) :
    Scoped k (writeAt k.entry i a w) := by
  refine ⟨⟨by rw [show (writeAt k.entry i a w).width = (expandedAt i).get!.1 from rfl, registered i hi]; decide,
    codeFits geom i hi, ?_, ?_⟩, i, hi, rfl, rfl⟩
  · intro p n same
    cases same
  · intro p n same
    cases same
    exact permit

private theorem argsScope (geom : Geometry .linuxRV 184 k) (i : Nat)
    (hi : i + 8 ≤ 32) : Within (argsRegion k) (address k.args i) 8 :=
  within_offset (geom.validReads _ (by simp [reads])) (by change i < 32; omega) hi

private theorem outputScope (geom : Geometry .linuxRV 184 k) (ok : successful k)
    (i : Nat) (hi : i < size k) : Within (outputRegion k) (address (output k) i) 1 :=
  within_offset (output_valid geom ok) (by rwa [output_size ok])
    (by rw [output_size ok]; omega)

private theorem inputScope (geom : Geometry .linuxRV 184 k) (ok : successful k)
    (i : Nat) (hi : i < k.count) : Within (inputRegion k) (address (input k) i) 1 :=
  within_offset (input_valid geom ok) (by rwa [input_size ok])
    (by rw [input_size ok]; omega)

private theorem validationScope (geom : Geometry .linuxRV 184 k) :
    ∀ e ∈ validation k, Scoped k e := by
  intro e member
  unfold validation at member
  repeat' split at member
  all_goals simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals repeat' (first | subst e | rcases member with member | member)
  all_goals first
    | exact plainScope geom _ (by decide)
    | exact readScope geom _ (by decide) (Or.inr (argsScope geom _ (by decide)))

private theorem headerScope (geom : Geometry .linuxRV 184 k) (ok : successful k) :
    ∀ e ∈ headerTrace k, Scoped k e := by
  intro e member
  simp only [headerTrace, headerPrefixTrace, headerSuffixTrace, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact plainScope geom _ (by decide)
    | exact writeScope geom _ (by decide) (Or.inl (outputScope geom ok _ (by unfold size messageSize; omega)))

private theorem copyScope (geom : Geometry .linuxRV 184 k) (ok : successful k) :
    ∀ e ∈ copyTrace k k.count, Scoped k e := by
  intro e member
  rw [copyTrace, List.mem_flatMap] at member
  obtain ⟨i, hi, mem⟩ := member
  have inside := List.mem_range.mp hi
  simp only [copyStepTrace, events, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact readScope geom 124 (by decide) (Or.inl (inputScope geom ok i inside))
  · exact writeScope geom 128 (by decide) (Or.inl (outputScope geom ok _ (by unfold size messageSize; omega)))
  · exact plainScope geom 132 (by decide)
  · exact plainScope geom 136 (by decide)
  · exact plainScope geom 140 (by decide)
  · exact plainScope geom 144 (by decide)

private theorem tailScope (geom : Geometry .linuxRV 184 k) (ok : successful k) :
    ∀ e ∈ tailTrace k, Scoped k e := by
  intro e member
  simp only [tailTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact writeScope geom 148 (by decide) (Or.inl (outputScope geom ok _ (by unfold size messageSize; omega)))
  · exact writeScope geom 152 (by decide) (Or.inl (outputScope geom ok _ (by unfold size messageSize; omega)))
  · exact writeScope geom 156 (by decide) (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩)
  · exact plainScope geom 160 (by decide)
  · exact plainScope geom 164 (by decide)

private theorem failureScope (geom : Geometry .linuxRV 184 k) :
    ∀ e ∈ failureTrace k, Scoped k e := by
  intro e member
  unfold failureTrace at member
  split at member <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at member <;>
    rcases member with rfl | rfl <;> exact plainScope geom _ (by decide)

private theorem traceScope (geom : Geometry .linuxRV 184 k) :
    ∀ e ∈ trace k, Scoped k e := by
  intro e h
  rcases List.mem_append.mp h with h | h
  · exact validationScope geom e h
  · by_cases ok : successful k
    · rw [if_pos ok] at h
      rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact headerScope geom ok e h
        · exact copyScope geom ok e h
      · exact tailScope geom ok e h
    · rw [if_neg ok] at h
      exact failureScope geom e h

private theorem noWritesOnFailure (k : Public) (bad : ¬ successful k) :
    ∀ e ∈ trace k, e.write = none := by
  intro e h
  simp only [trace, if_neg bad, List.mem_append] at h
  rcases h with member | member
  · unfold validation at member
    repeat' split at member
    all_goals simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
    all_goals repeat' (first | subst e | rcases member with member | member)
    all_goals rfl
  · unfold failureTrace at member
    split at member <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at member <;>
      rcases member with rfl | rfl <;> rfl

private theorem traceLength (k : Public) : (trace k).length ≤ workBound .linuxRV k.count := by
  have lead : (validation k).length ≤ 12 := by
    unfold validation
    repeat' split <;> simp
  have copies : (copyTrace k k.count).length = 6*k.count := by
    unfold copyTrace
    induction k.count with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp [copyStepTrace, events]
      omega
  unfold trace
  split
  · simp [workBound, copies, headerTrace, headerPrefixTrace, headerSuffixTrace, tailTrace]
    omega
  · unfold failureTrace
    split <;> simp [workBound] <;> omega

private theorem avoidsResume (geom : Geometry .linuxRV 184 k) (e : Access)
    (scope : Scoped k e) : e.pc ≠ k.resume := by
  obtain ⟨off, member, pc, _⟩ := scope.2
  have fit := (fetch_extent off member).2
  change off + 4 ≤ 184 at fit
  have valid := geom.validReads (codeRegion 184 k) (by simp [reads])
  intro eEq
  apply geom.resumeOutside
  rw [← eEq, pc]
  exact inside_offset valid (by change off < 184; omega)

private theorem outcome (entry : Loaded l s) (run : machine.run l s es t) :
    ∃ ex : Execution l s, es = trace (key l s) ∧ t = ex.terminal := by
  obtain ⟨ex⟩ := execute entry
  have scope := traceScope entry.geometry
  have noResume : ∀ e ∈ trace (key l s), e.pc ≠ continuation l :=
    fun e mem => avoidsResume entry.geometry e (scope e mem)
  obtain ⟨sameTrace, sameMachine⟩ := Executes.unique run.1 ex.ran run.2.1 ex.pc run.2.2.1 noResume
  have metadataEq := run.2.2.2.trans ex.metadata.symm
  have repack (g : Guest) : {g with machine := g.machine} = g := by cases g; rfl
  have sameBase := congrArg (fun g : Guest => {g with machine := t.machine}) metadataEq
  have newMachine := congrArg (fun m : RAMMachine => {ex.terminal with machine := m}) sameMachine
  exact ⟨ex, sameTrace, (repack t).symm.trans (sameBase.trans (newMachine.trans (repack _)))⟩

private theorem allRuns : Across machine (Facts machine) := by
  intro l s es t entry run
  obtain ⟨result, rfl, rfl⟩ := outcome entry run
  have scope := traceScope entry.geometry
  refine ⟨result.status, result.result, result.frame, result.abi, entry.borrowed,
    fun e he => (scope e he).1, traceLength _, fun e he => (scope e he).2, ?_, ?_⟩
  · intro h
    have bad : ¬ successful (key l s) := fun ok => h (result.status.trans (by rw [ok]; rfl))
    funext q
    have physical := congrArg Guest.physicalAt result.metadata
    change result.terminal.physicalAt = s.physicalAt at physical
    change liveByte result.terminal result.terminal.machine q = liveByte s s.machine q
    unfold liveByte
    rw [physical, result.rollback bad]
  · intro h
    have bad : ¬ successful (key l s) := fun ok => h (result.status.trans (by rw [ok]; rfl))
    exact noWritesOnFailure _ bad

theorem linux_equal : LinuxExpected := by
  apply completed
  · intro load
    rw [load.callIdentity, load.entryIdentity, ← load.linkedTarget]
    ac_rfl
  · intro l s entry
    obtain ⟨ex⟩ := execute entry
    have scope := traceScope entry.geometry
    exact ⟨_, ex.terminal, ex.ran, ex.pc, fun e he => avoidsResume entry.geometry e (scope e he), ex.metadata⟩
  · exact allRuns
  · intro l l' s s' es es' t t' entry entry' run run' publicEq
    obtain ⟨_, h, _⟩ := outcome entry run
    obtain ⟨_, h', _⟩ := outcome entry' run'
    change key l s = key l' s' at publicEq
    rw [h, h', publicEq]

end Quic.CertMessage.RISCV64
