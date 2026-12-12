import Proofs.QuicAppendInLeafX86_64Run
import Std.Tactic.BVDecide

namespace Quic.AppendIn.Leaf.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
set_option linter.unusedSimpArgs false

theorem loopTraceRange (base src dest : Val) (n : Nat) :
    loopTrace base src dest n =
      (List.range n).flatMap (fun i => byteTrace base (atOffset src i) (atOffset dest i)) := by
  induction n generalizing src dest with
  | zero => rfl
  | succ n ih =>
    rw [loopTrace, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, ih]
    have shift (a : Val) (i : Nat) : atOffset (a + 1) i = atOffset a (i + 1) := by
      simpa [atOffset, Nat.add_comm] using offset_add a 1 i
    simp [atOffset, Function.comp_def, shift, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm]
    congr 1
    funext i
    congr 1 <;> ac_rfl

def Scoped (os : OS) (k : Public) (e : Access) : Prop :=
  Safe os.profile k e ∧ ∃ i ∈ offsets, e.pc = atOffset k.entry i ∧ e.width = width i

private theorem codeFits (os : OS) (geom : Geometry os.profile k) (i w : Nat)
    (off : i < 68) (last : i+w ≤ 68) : Within (codeRegion os.profile k) (atOffset k.entry i) w := by
  have valid := geom.validReads (codeRegion os.profile k) (by simp [readLoans])
  apply within_offset valid
  · simpa [codeRegion, codeLength] using off
  · simpa [codeRegion, codeLength] using last

private theorem baseFits (r : Region) : Within r r.base r.size := ⟨Nat.le_refl _, Nat.le_refl _⟩

private theorem plainScope (os : OS) (geom : Geometry os.profile k) (i w : Nat)
    (hi : i ∈ offsets) (hw : width i = w) (positive : 0 < w) (off : i < 68)
    (last : i+w ≤ 68) : Scoped os k (plain k.entry i w) := by
  refine ⟨?_, ⟨i,hi,rfl,hw.symm⟩⟩
  refine ⟨positive, codeFits os geom _ _ off last, ?_, ?_⟩ <;> (intro a n h; cases h)

private theorem readScope (os : OS) (geom : Geometry os.profile k) (i w : Nat)
    (hi : i ∈ offsets) (hw : width i = w) (positive : 0 < w) (off : i < 68)
    (last : i+w ≤ 68)
    (permit : Within (countRegion k) a n ∨ Within (lengthRegion k) a n ∨
      Within (sourceRegion k) a n ∨ Within (stackRegion os.profile k) a n) :
    Scoped os k (readAt k.entry i w a n) := by
  refine ⟨?_, ⟨i,hi,rfl,hw.symm⟩⟩
  refine ⟨positive, codeFits os geom _ _ off last, ?_, ?_⟩
  · intro a n h
    cases h
    exact permit
  · intro a n h
    cases h

private theorem writeScope (os : OS) (geom : Geometry os.profile k) (i w : Nat)
    (hi : i ∈ offsets) (hw : width i = w) (positive : 0 < w) (off : i < 68)
    (last : i+w ≤ 68) (room : fits k.used k.count)
    (state : Within (stateRegion k) a n)
    (permit : Within (countRegion k) a n ∨ Within (destination k) a n) :
    Scoped os k (writeAt k.entry i w a n) := by
  refine ⟨?_, ⟨i,hi,rfl,hw.symm⟩⟩
  refine ⟨positive, codeFits os geom _ _ off last, ?_, ?_⟩
  · intro a n h
    cases h
  · intro a n h
    cases h
    exact ⟨room,state,permit⟩

private theorem loopScoped (os : OS) (geom : Geometry os.profile k)
    (room : fits k.used k.count) :
    ∀ e ∈ loopTrace k.entry k.src (dst k) k.count, Scoped os k e := by
  intro e member
  rw [loopTraceRange, List.mem_flatMap] at member
  obtain ⟨i, member, he⟩ := member
  have hi := List.mem_range.mp member
  have count := geom.sourceExtent
  have cap := capacity_sum room
  simp only [byteTrace, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · apply readScope os geom 36 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    exact .inr (.inr (.inl (within_offset (geom.validReads _ (by simp [readLoans]))
      (show i < k.extent by omega) (show i+1 ≤ k.extent by omega))))
  · apply writeScope os geom 39 3 (by decide) (by decide) (by decide) (by decide) (by decide) room
    · rw [at_dst]
      exact within_offset geom.validState (show 8+k.used+i < 8+capacity by omega)
        (show 8+k.used+i+1 ≤ 8+capacity by omega)
    · exact .inr (within_offset (dst_valid geom.validState room (Nat.zero_lt_of_lt hi))
        (show i < (destination k).size from hi) (show i+1 ≤ (destination k).size from by
          change i+1 ≤ k.count; omega))
  all_goals exact plainScope os geom _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem traceScoped (os : OS) (geom : Geometry os.profile k) :
    ∀ e ∈ trace k, Scoped os k e := by
  let headers := [readAt k.entry 0 3 k.state 8, readAt k.entry 3 3 k.length 8,
    plain k.entry 6 6, plain k.entry 12 3]
  have header : ∀ e ∈ headers, Scoped os k e := by
    intro e he
    simp only [headers, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact readScope os geom 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (.inl (baseFits _))
    · exact readScope os geom 3 3 (by decide) (by decide) (by decide) (by decide) (by decide) (.inr (.inl (baseFits _)))
    all_goals exact plainScope os geom _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have stackFits : Within (stackRegion os.profile k) k.sp 8 := by
    cases os <;> exact baseFits _
  have reject : ∀ e ∈ [plain k.entry 62 5, readAt k.entry 67 1 k.sp 8], Scoped os k e := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact plainScope os geom _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact readScope os geom _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (.inr (.inr (.inr stackFits)))
  intro e he
  by_cases badUsed : capacity < k.used
  · simp only [trace, if_pos badUsed, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (h | rfl) | (rfl | rfl)
    · exact header e (by simpa [headers] using h)
    · exact plainScope os geom _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact reject _ (by simp)
    · exact reject _ (by simp)
  · by_cases badCount : capacity - k.used < k.count
    · simp only [trace, if_neg badUsed, if_pos badCount, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with (h | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)
      all_goals first
        | solve | exact header _ (by simpa [headers] using h)
        | solve | exact plainScope os geom _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
        | solve | exact reject _ (by simp)
    · have room : fits k.used k.count := ⟨Nat.le_of_not_lt badUsed, Nat.le_of_not_lt badCount⟩
      simp only [trace, if_neg badUsed, if_neg badCount, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with (((h | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | loop) | (rfl | rfl | rfl)
      all_goals first
        | solve | exact header _ (by simpa [headers] using h)
        | solve | exact plainScope os geom _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
        | solve | exact loopScoped os geom room _ loop
        | solve | exact readScope os geom _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (.inr (.inr (.inr stackFits)))
        | apply writeScope os geom 56 3 (by decide) (by decide) (by decide) (by decide) (by decide) room
          · exact ⟨Nat.le_refl _, by change k.state.toNat + 8 ≤ k.state.toNat + (8+capacity); omega⟩
          · exact .inl (baseFits _)

theorem traceLength (os : OS) (k : Public) : (trace k).length ≤ workBound os.profile k.count := by
  have cost : workBound os.profile k.count = 14 + 6 * k.count := by cases os <;> rfl
  rw [cost]
  unfold trace
  by_cases first : capacity < k.used
  · simp [first]; omega
  · by_cases second : capacity - k.used < k.count
    · simp [first, second]; omega
    · simp [first, second, loopTraceLength]; omega

private theorem once (loaded : Loaded os l s) (steps : (machine os).run l s es t) :
    es = trace (key l s) ∧ RunResult (key l s) s t := by
  obtain ⟨u, known, correctness⟩ := run loaded
  have same := deterministic steps known
  exact ⟨same.1, same.2.symm ▸ correctness⟩

private theorem allRuns (os : OS) : Across (machine os) (Facts (machine os)) := by
  intro l s es t loaded steps
  have eq := once loaded steps
  let k := key l s
  have outcome := eq.2
  have internal := show frame s t from ⟨outcome.core.1, outcome.core.2, outcome.metadata⟩
  have fullFrame : Frame (machine os) k s t := ⟨internal, outcome.other⟩
  have abi : (machine os).abi l s t := ⟨outcome.pc, outcome.live, outcome.stack, internal⟩
  have scope := traceScoped os loaded.geometry
  have bounded : es.length ≤ workBound os.profile k.count := by rw [eq.1]; exact traceLength os k
  have ordinary : ∀ e ∈ es, (machine os).ordinary l.actualEntry e := by
    rw [eq.1]
    intro e he
    have h := scope e he
    exact h.2
  have safety : ∀ e ∈ es, Safe os.profile k e := by
    rw [eq.1]
    exact fun e he => (scope e he).1
  have copied (room : fits k.used k.count) :
      ∀ i < k.count, t.cpu.mem.read (atOffset (dst k) i) = s.cpu.mem.read (atOffset k.src i) :=
    (outcome.bounds room).2.2
  refine ⟨?_, ?_, copied, abi, loaded.borrowed, safety, bounded, ordinary⟩
  · refine ⟨?_, ?_, fullFrame⟩
    · change t.cpu.regs.rax = BitVec.ofNat 64 (result (machine os) k s).1
      unfold result reference
      by_cases room : fits k.used k.count
      · rw [if_pos room]
        exact (outcome.bounds room).1
      · rw [if_neg room]
        exact (outcome.reject room).1
    · by_cases room : fits k.used k.count
      · exact output_of_bytes _ _ _ loaded.geometry room (outcome.bounds room).2.1 (copied room) fullFrame
      · have mem := (outcome.reject room).2
        apply output_of_rejection (m := machine os) k s t room
        · change t.cpu.mem.readSize .q s.cpu.regs.rdi = BitVec.ofNat 64 k.used
          rw [mem]
          change _ = BitVec.ofNat 64 (s.cpu.mem.readSize .q s.cpu.regs.rdi).toNat
          simp
        · intro a
          exact congrArg (fun m : Mem => m.read a) mem
  · intro bad a
    by_cases room : fits k.used k.count
    · exact (bad (outcome.bounds room).1).elim
    · exact congrArg (fun m : Mem => m.read a) (outcome.reject room).2

private theorem baseline (os : OS) : Baseline.Equal (requirements (machine os)) := by
  apply completed (machine os)
  · intro l
    rw [l.callIdentity, l.entryIdentity, ← l.linkedTarget]
    bv_omega
  · intro l s hf
    obtain ⟨u, steps, _⟩ := run hf
    exact ⟨trace (key l s), u, steps⟩
  · exact allRuns os
  · intro l l' s s' es es' t t' loaded loaded' run₁ run₂ hk
    exact (once loaded run₁).1.trans ((congrArg trace hk).trans (once loaded' run₂).1.symm)

theorem linux_equal : LinuxExpected := baseline .linux
theorem macos_equal : MacosExpected := baseline .macos
theorem windows_equal : WindowsExpected := baseline .windows

end Quic.AppendIn.Leaf.X86_64
