import Proofs.QuicAppendInLeafRISCV64Run

noncomputable section
namespace Quic.AppendIn.Leaf.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 3000000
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

def Scoped (k : Public) (e : Access) : Prop :=
  Safe .linuxRV k e ∧ e.width = 4 ∧ ∃ i ∈ offsets, e.pc = atOffset k.entry i

private theorem codeFits (geom : Geometry .linuxRV k) (i : Nat) (hi : i ∈ offsets) :
    Within (codeRegion .linuxRV k) (atOffset k.entry i) 4 := by
  have valid := geom.validReads (codeRegion .linuxRV k) (by simp [readLoans])
  have within := (offsetBound i hi).1
  apply within_offset valid
  · change i < 88; omega
  · exact within

private theorem baseFits (r : Region) : Within r r.base r.size := ⟨Nat.le_refl _, Nat.le_refl _⟩

private theorem plainScope (geom : Geometry .linuxRV k) (i : Nat) (hi : i ∈ offsets) :
    Scoped k (plain k.entry i) := by
  refine ⟨⟨by change 0 < 4; decide,codeFits geom i hi,?_,?_⟩,rfl,i,hi,rfl⟩ <;> (intro a n h; cases h)

private theorem readScope (geom : Geometry .linuxRV k) (i : Nat) (hi : i ∈ offsets)
    (permit : Within (countRegion k) a n ∨ Within (lengthRegion k) a n ∨
      Within (sourceRegion k) a n ∨ Within (stackRegion .linuxRV k) a n) :
    Scoped k (readAt k.entry i a n) := by
  refine ⟨⟨by change 0 < 4; decide,codeFits geom i hi,?_,?_⟩,rfl,i,hi,rfl⟩
  · intro p w h; cases h; exact permit
  · intro p w h; cases h

private theorem writeScope (geom : Geometry .linuxRV k) (i : Nat) (hi : i ∈ offsets)
    (room : fits k.used k.count) (state : Within (stateRegion k) a n)
    (permit : Within (countRegion k) a n ∨ Within (destination k) a n) :
    Scoped k (writeAt k.entry i a n) := by
  refine ⟨⟨by change 0 < 4; decide,codeFits geom i hi,?_,?_⟩,rfl,i,hi,rfl⟩
  · intro p w h; cases h
  · intro p w h; cases h; exact ⟨room,state,permit⟩

private theorem loopScoped (geom : Geometry .linuxRV k) (room : fits k.used k.count) :
    ∀ e ∈ loopTrace k.entry k.src (dst k) k.count, Scoped k e := by
  intro e member
  rw [loopTraceRange, List.mem_flatMap] at member
  obtain ⟨i, member, he⟩ := member
  have hi := List.mem_range.mp member
  have count := geom.sourceExtent
  have cap := capacity_sum room
  simp only [byteTrace, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · apply readScope geom 44 (by decide)
    exact .inr (.inr (.inl (within_offset (geom.validReads _ (by simp [readLoans]))
      (show i < k.extent by omega) (show i+1 ≤ k.extent by omega))))
  · apply writeScope geom 48 (by decide) room
    · rw [at_dst]
      exact within_offset geom.validState (show 8 + k.used + i < 8+capacity by omega)
        (show 8 + k.used + i+1 ≤ 8+capacity by omega)
    · exact .inr (within_offset (dst_valid geom.validState room (Nat.zero_lt_of_lt hi))
        (show i < (destination k).size from hi) (show i+1 ≤ (destination k).size from by
          change i+1 ≤ k.count; omega))
  all_goals exact plainScope geom _ (by decide)

theorem traceScoped (geom : Geometry .linuxRV k) : ∀ e ∈ trace k, Scoped k e := by
  have header : ∀ e ∈ headers k, Scoped k e := by
    intro e he
    simp only [headers, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact readScope geom 0 (by decide) (.inl (baseFits _))
    · exact readScope geom 4 (by decide) (.inr (.inl (baseFits _)))
    all_goals exact plainScope geom _ (by decide)
  intro e he
  by_cases badUsed : capacity < k.used
  · simp only [trace, if_pos badUsed, failTail, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (h | rfl) | (rfl | rfl)
    · exact header e h
    all_goals exact plainScope geom _ (by decide)
  · by_cases badCount : capacity-k.used < k.count
    · simp only [trace, if_neg badUsed, if_pos badCount, checks, failTail, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with (h | rfl | rfl | rfl) | (rfl | rfl)
      · exact header e h
      all_goals exact plainScope geom _ (by decide)
    · have room : fits k.used k.count := ⟨Nat.le_of_not_lt badUsed,Nat.le_of_not_lt badCount⟩
      simp only [trace, if_neg badUsed, if_neg badCount, checks, setup, passTail, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with (((h | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | loop) | (rfl | rfl | rfl)
      all_goals first
        | solve | exact header _ h
        | solve | exact plainScope geom _ (by decide)
        | solve | exact loopScoped geom room _ loop
        | apply writeScope geom 68 (by decide) room
          · exact ⟨Nat.le_refl _, by change k.state.toNat + 8 ≤ k.state.toNat + (8+capacity); omega⟩
          · exact .inl (baseFits _)

theorem traceLength (k : Public) : (trace k).length ≤ workBound .linuxRV k.count := by
  change (trace k).length ≤ 14 + 6*k.count
  unfold trace
  by_cases first : capacity < k.used
  · simp [first,headers,failTail]; omega
  · by_cases second : capacity-k.used < k.count
    · simp [first,second,headers,checks,failTail]; omega
    · simp [first,second,headers,checks,setup,passTail,loopTraceLength]; omega

private theorem once (loaded : Loaded l s) (steps : machine.run l s es t) :
    es = trace (key l s) ∧ RunResult (key l s) s t.machine := by
  obtain ⟨u, known, correctness⟩ := run loaded
  have same := deterministic steps.1 known
  exact ⟨same.1, same.2.symm ▸ correctness⟩

private theorem allRuns : Across machine (Facts machine) := by
  intro l s es t loaded steps
  have eq := once loaded steps
  let k := key l s
  have outcome := eq.2
  have guestSame := steps.2
  have byteAt (a : Word) : liveByte t t.machine a = liveByte s t.machine a := by
    have same := congrArg Guest.physicalAt guestSame
    change t.physicalAt = s.physicalAt at same
    simp [liveByte, same]
  have wordAt (a : Word) : read64 t a = liveWord s t.machine a := by
    apply mappedBytes_eq
    intro i hi
    exact byteAt _
  have internal : frame s t := ⟨outcome.frame,outcome.shell,guestSame⟩
  have fullFrame : Frame machine k s t := ⟨internal, fun a h₁ h₂ => (byteAt a).trans (outcome.other a h₁ h₂)⟩
  have abi : machine.abi l s t := ⟨outcome.pc,internal⟩
  have scope := traceScoped loaded.geometry
  have bounded : es.length ≤ workBound .linuxRV k.count := by rw [eq.1]; exact traceLength k
  have ordinary : ∀ e ∈ es, machine.ordinary l.actualEntry e := by
    rw [eq.1]
    exact fun e he => (scope e he).2
  have safety : ∀ e ∈ es, Safe .linuxRV k e := by
    rw [eq.1]
    exact fun e he => (scope e he).1
  have copied (room : fits k.used k.count) :
      ∀ i < k.count, liveByte t t.machine (atOffset (dst k) i) = liveByte s s.machine (atOffset k.src i) :=
    fun i hi => (byteAt _).trans ((outcome.bounds room).2.2 i hi)
  refine ⟨?_, ?_, copied, abi, loaded.borrowed, safety, bounded, ordinary⟩
  · refine ⟨?_, ?_, fullFrame⟩
    · change reg t.machine .x10 = BitVec.ofNat 64 (result machine k s).1
      unfold result reference
      by_cases room : fits k.used k.count
      · rw [if_pos room]; exact (outcome.bounds room).1
      · rw [if_neg room]; exact (outcome.reject room).1
    · by_cases room : fits k.used k.count
      · exact output_of_bytes _ _ _ loaded.geometry room
          ((wordAt k.state).trans (outcome.bounds room).2.1) (copied room) fullFrame
      · have mem := (outcome.reject room).2
        apply output_of_rejection (m := machine) k s t room
        · have word : liveWord s s.machine k.state = BitVec.ofNat 64 k.used := by
            change liveWord s s.machine k.state = BitVec.ofNat 64 (liveWord s s.machine k.state).toNat
            simp
          exact (wordAt k.state).trans ((liveWord_mem mem k.state).trans word)
        · intro a
          exact (byteAt a).trans (byteEqual s mem a)
  · intro bad a
    by_cases room : fits k.used k.count
    · exact (bad (outcome.bounds room).1).elim
    · exact (byteAt a).trans (byteEqual s (outcome.reject room).2 a)

theorem linux_equal : LinuxExpected := by
  apply completed machine
  · intro l
    rw [l.callIdentity, l.entryIdentity, ← l.linkedTarget]
    bv_omega
  · intro l s hf
    obtain ⟨u, steps, _⟩ := run hf
    exact ⟨trace (key l s), {s with machine := u}, steps, rfl⟩
  · exact allRuns
  · intro l l' s s' es es' t t' loaded loaded' run₁ run₂ hk
    exact (once loaded run₁).1.trans ((congrArg trace hk).trans (once loaded' run₂).1.symm)

end Quic.AppendIn.Leaf.RISCV64
