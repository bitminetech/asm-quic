import Proofs.QuicAppendInLeafARM64Run
import Std.Tactic.BVDecide

namespace Quic.AppendIn.Leaf.ARM64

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
  Safe os.profile k e ∧ (∃ i < words.length, e.pc = site k.entry i) ∧ e.width = 4

private theorem codeFits (os : OS) (geom : Geometry os.profile k) (i : Nat) (hi : i < 20) :
    Within (codeRegion os.profile k) (site k.entry i) 4 := by
  have valid := geom.validReads (codeRegion os.profile k) (by simp [readLoans])
  change Within (codeRegion os.profile k) (atOffset (codeRegion os.profile k).base (4*i)) 4
  apply within_offset valid
  · change 4*i < imageLength os.profile
    rw [codeLength]
    omega
  · change 4*i + 4 ≤ imageLength os.profile
    rw [codeLength]
    omega

private theorem baseFits (r : Region) : Within r r.base r.size := ⟨Nat.le_refl _, Nat.le_refl _⟩

private theorem plainScope (os : OS) (geom : Geometry os.profile k) (i : Nat) (hi : i < 20) :
    Scoped os k (plain k.entry i) := by
  refine ⟨?_, ⟨i,hi,rfl⟩, rfl⟩
  unfold Safe
  refine ⟨by change 0 < 4; decide, codeFits os geom i hi, ?_, ?_⟩ <;>
    (intro a w h; cases h)

private theorem readScope (os : OS) (geom : Geometry os.profile k) (i : Nat) (hi : i < 20)
    (permit : Within (countRegion k) a w ∨ Within (lengthRegion k) a w ∨
      Within (sourceRegion k) a w ∨ Within (stackRegion os.profile k) a w) :
    Scoped os k (readEvent k.entry i a w) := by
  refine ⟨?_, ⟨i,hi,rfl⟩, rfl⟩
  unfold Safe
  refine ⟨by change 0 < 4; decide, codeFits os geom i hi, ?_, ?_⟩
  · intro p n eq
    cases eq
    exact permit
  · intro p n eq
    cases eq

private theorem writeScope (os : OS) (geom : Geometry os.profile k) (i : Nat) (hi : i < 20)
    (room : fits k.used k.count)
    (state : Within (stateRegion k) a w)
    (permit : Within (countRegion k) a w ∨ Within (destination k) a w) :
    Scoped os k (writeEvent k.entry i a w) := by
  refine ⟨?_, ⟨i,hi,rfl⟩, rfl⟩
  unfold Safe
  refine ⟨by change 0 < 4; decide, codeFits os geom i hi, ?_, ?_⟩
  · intro p n eq
    cases eq
  · intro p n eq
    cases eq
    exact ⟨room, state, permit⟩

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
  rcases he with rfl | rfl | rfl | rfl
  · apply readScope os geom 11 (by decide)
    exact .inr (.inr (.inl (within_offset (geom.validReads _ (by simp [readLoans]))
      (show i < k.extent by omega) (show i+1 ≤ k.extent by omega))))
  · apply writeScope os geom 12 (by decide) room
    · rw [at_dst]
      exact within_offset geom.validState (show 8+k.used+i < 8+capacity by omega)
        (show 8+k.used+i+1 ≤ 8+capacity by omega)
    · exact .inr (within_offset (dst_valid geom.validState room (Nat.zero_lt_of_lt hi))
        (show i < (destination k).size from hi) (show i+1 ≤ (destination k).size from by
          change i+1 ≤ k.count; omega))
  · exact plainScope os geom 13 (by decide)
  · exact plainScope os geom 14 (by decide)

theorem traceScoped (os : OS) (geom : Geometry os.profile k) :
    ∀ e ∈ trace k, Scoped os k e := by
  let headers := [readEvent k.entry 0 k.state 8, readEvent k.entry 1 k.length 8,
    plain k.entry 2, plain k.entry 3]
  have header : ∀ e ∈ headers, Scoped os k e := by
    intro e he
    simp only [headers, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact readScope os geom 0 (by decide) (.inl (baseFits _))
    · exact readScope os geom 1 (by decide) (.inr (.inl (baseFits _)))
    · exact plainScope os geom 2 (by decide)
    · exact plainScope os geom 3 (by decide)
  have traverses : ∀ e ∈ withinTrace k.entry ++ ([7,8,9,10].map (plain k.entry)), Scoped os k e := by
    intro e he
    simp only [withinTrace, List.mem_append, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
      exact plainScope os geom _ (by decide)
  intro e he
  by_cases badUsed : capacity < k.used
  · unfold trace at he
    rw [if_pos badUsed] at he
    rcases List.mem_append.mp he with h | h
    · exact header e h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> exact plainScope os geom _ (by decide)
  · by_cases badCount : capacity - k.used < k.count
    · unfold trace at he
      rw [if_neg badUsed, if_pos badCount] at he
      rcases List.mem_append.mp he with h | h
      · exact header e h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl <;> exact plainScope os geom _ (by decide)
    · have room : fits k.used k.count := ⟨Nat.le_of_not_lt badUsed, Nat.le_of_not_lt badCount⟩
      unfold trace at he
      rw [if_neg badUsed, if_neg badCount] at he
      rcases List.mem_append.mp he with rest | h
      · rcases List.mem_append.mp rest with pre | loop
        · rcases List.mem_append.mp pre with pre' | setup
          · rcases List.mem_append.mp pre' with h | checks
            · exact header e h
            · exact traverses e (List.mem_append.mpr (.inl checks))
          · exact traverses e (List.mem_append.mpr (.inr setup))
        · exact loopScoped os geom room e loop
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl
        · apply writeScope os geom 15 (by decide) room
          · exact ⟨Nat.le_refl _, by change k.state.toNat + 8 ≤ k.state.toNat + (8+capacity); omega⟩
          · exact .inl (baseFits _)
        · exact plainScope os geom 16 (by decide)
        · exact plainScope os geom 17 (by decide)

theorem traceLength (os : OS) (k : Public) : (trace k).length ≤ workBound os.profile k.count := by
  have cost : workBound os.profile k.count = 14 + 4 * k.count := by cases os <;> rfl
  rw [cost]
  unfold trace
  by_cases first : capacity < k.used
  · simp [first]; omega
  · by_cases second : capacity - k.used < k.count
    · simp [first, second]; omega
    · simp [first, second, withinTrace, loopTraceLength]
      omega

private theorem extraction (run : RunResult (key l s) s.cpu t.cpu)
    (other : t.extent = s.extent ∧ t.outside = s.outside) :
    frame s t := ⟨run.core.1, run.core.2, run.permissions, other.1, other.2⟩

private theorem once (loaded : Loaded os l s) (steps : (machine os).run l s es t) :
    es = trace (key l s) ∧ RunResult (key l s) s.cpu t.cpu := by
  obtain ⟨u, known, correctness⟩ := run loaded
  have same := deterministic steps.1 known
  exact ⟨same.1, same.2.symm ▸ correctness⟩

private theorem allRuns (os : OS) : Across (machine os) (Facts (machine os)) := by
  intro l s es t loaded steps
  have eq := once loaded steps
  let k := key l s
  have outcome := eq.2
  have internal := extraction outcome steps.2
  have fullFrame : Frame (machine os) k s t := ⟨internal, outcome.other⟩
  have sp := congrArg Arm64.State.sp outcome.core.2
  have abi : (machine os).abi l s t := ⟨outcome.pc, outcome.live, sp, internal⟩
  have scope := traceScoped os loaded.geometry
  have bounded : es.length ≤ workBound os.profile k.count := by rw [eq.1]; exact traceLength os k
  have ordinary : ∀ e ∈ es, (machine os).ordinary l.actualEntry e := by
    rw [eq.1]
    intro e he
    have h := scope e he
    exact ⟨h.2.2,h.2.1⟩
  have safety : ∀ e ∈ es, Safe os.profile k e := by
    rw [eq.1]
    exact fun e he => (scope e he).1
  have copied (room : fits k.used k.count) :
      ∀ i < k.count, t.cpu.mem.read8 (atOffset (dst k) i) = s.cpu.mem.read8 (atOffset k.src i) :=
    (outcome.bounds room).2.2
  refine ⟨?_, ?_, copied, abi, loaded.borrowed, safety, bounded, ordinary⟩
  · refine ⟨?_, ?_, fullFrame⟩
    · change reg t.cpu 0 = BitVec.ofNat 64 (result (machine os) k s).1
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
        · change t.cpu.mem.read64 (reg s.cpu 0) = BitVec.ofNat 64 k.used
          rw [mem]
          change _ = BitVec.ofNat 64 (s.cpu.mem.read64 (reg s.cpu 0)).toNat
          simp
        · intro a
          exact congrArg (fun m : Memory => m.read8 a) mem
  · intro bad a
    by_cases room : fits k.used k.count
    · exact (bad (outcome.bounds room).1).elim
    · exact congrArg (fun m : Memory => m.read8 a) (outcome.reject room).2

private theorem baseline (os : OS) : Baseline.Equal (requirements (machine os)) := by
  apply completed (machine os)
  · intro l
    rw [l.callIdentity, l.entryIdentity, ← l.linkedTarget]
    bv_omega
  · intro l s hf
    obtain ⟨u, steps, _⟩ := run hf
    exact ⟨trace (key l s), {s with cpu := u}, steps, rfl, rfl⟩
  · exact allRuns os
  · intro l l' s s' es es' t t' loaded loaded' run₁ run₂ hk
    exact (once loaded run₁).1.trans ((congrArg trace hk).trans (once loaded' run₂).1.symm)

theorem linux_equal : LinuxExpected := baseline .linux
theorem macos_equal : MacosExpected := baseline .macos
theorem windows_equal : WindowsExpected := baseline .windows

end Quic.AppendIn.Leaf.ARM64
