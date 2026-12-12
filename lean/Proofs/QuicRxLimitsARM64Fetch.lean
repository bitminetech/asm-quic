import Proofs.QuicRxLimitsARM64Plan

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

namespace Quic.RxLimits.ARM64
open Arm64 Baseline

theorem image_size (os : OS) : imageExtent os.profile = 160 := by cases os <;> rfl

theorem observed_site_inside (os : OS) (p : Public) (g : Geometry os.profile p)
    {i : Nat} (hi : i < 40) : Fits (codeRegion os.profile p) (site p.entry i) 4 := by
  apply fits_offset _ g.codeValid
  · change 4 * i + 4 ≤ imageExtent os.profile
    rw [image_size]
    omega
  · decide

theorem observed_not_return (os : OS) (p : Public) (g : Geometry os.profile p)
    (outside : ¬ (codeRegion os.profile p).Contains p.returnPC) {i : Nat} (hi : i < 40) :
    site p.entry i ≠ p.returnPC :=
  fun e => outside (e ▸ (by
    simpa [address] using fits_contains _ g.codeValid (observed_site_inside os p g hi)
      (show 0 < 4 by decide)))

private theorem store_apart (os : OS) (p : Public) (g : Geometry os.profile p)
    {i : Nat} {a : Address} {w : Nat} (wr : (expectedObservation p i).write = some (a,w))
    (k j : Nat) (hk : k < 8) (hj : j < 160) : address p.entry j ≠ address a k := by
  have code : (codeRegion os.profile p).Contains (address p.entry j) :=
    inside_offset _ g.codeValid (by change j < imageExtent os.profile; rw [image_size]; exact hj)
  have sep := g.separate
  have sepStream := (List.pairwise_cons.mp sep).1 (codeRegion os.profile p) (by simp)
  have sepConnection := (List.pairwise_cons.mp (List.pairwise_cons.mp sep).2).1
    (codeRegion os.profile p) (by simp)
  have sepOutput := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
    (List.pairwise_cons.mp sep).2).2).2).1 (codeRegion os.profile p) (by simp)
  have s320 : Fits p.buffers.streamRegion (address p.buffers.stream 320) 8 :=
    fits_offset p.buffers.streamRegion g.streamValid (by change _ ≤ 352; decide) (by decide)
  have s328 : Fits p.buffers.streamRegion (address p.buffers.stream 328) 8 :=
    fits_offset p.buffers.streamRegion g.streamValid (by change _ ≤ 352; decide) (by decide)
  have c2136 : Fits p.buffers.connectionRegion (address p.buffers.connection 2136) 8 :=
    fits_offset p.buffers.connectionRegion g.connectionValid (by change _ ≤ 2520; decide) (by decide)
  unfold expectedObservation at wr
  split at wr <;> simp at wr
  all_goals obtain ⟨rfl, rfl⟩ := wr
  all_goals intro equal
  all_goals rw [equal] at code
  · exact sepStream _ (fits_contains _ g.streamValid s320 hk) code
  · exact sepConnection _ (fits_contains _ g.connectionValid c2136 hk) code
  · exact sepStream _ (fits_contains _ g.streamValid s328 hk) code
  · exact sepOutput _ (inside_offset _ g.outputValid hk) code

theorem plan_exec (os : OS) (p : Public) (g : Geometry os.profile p)
    (outside : ¬ (codeRegion os.profile p).Contains p.returnPC)
    (rows : List Nat) (valid : ∀ i ∈ rows, i < 40) (s t : State)
    (plan : Plan p rows s t) (live : s.status = .Running)
    (loaded : HasImage p.entry s.mem) (ret : t.pc = p.returnPC) :
    Executes p.entry p.returnPC (rows.map (expectedObservation p)) s t ∧ preserved s t := by
  induction rows generalizing s with
  | nil =>
    have eql : s = t := plan
    subst t
    exact ⟨.done s ret, ⟨fun _ _ _ _ _ _ _ => rfl, rfl⟩⟩
  | cons i rows ih =>
    obtain ⟨pc, permit, e, tail⟩ := plan
    have hi := valid i (by simp)
    have hword : i < words.length := hi
    let scalarState := scalar p.entry s i
    have obs : observation (instructions[i]'(by exact hi)) s = expectedObservation p i := by
      rw [List.getElem?_eq_getElem (show i < instructions.length from hi)] at e
      exact Option.some.inj e
    have machine := scalar_correct p.entry s ⟨i, hword⟩ pc permit
    have keep := scalar_preserved p s i hi
    have live' : scalarState.status = .Running := (congrArg State.status keep.2).trans live
    have loaded' : HasImage p.entry scalarState.mem := by
      change HasImage p.entry (scalar p.entry s i).mem
      rw [scalar_mem p s ⟨i, hword⟩ obs]
      split
      · exact loaded
      · rename_i a w h
        apply preserveImage _ _ _ _ loaded
        exact fun k hk j hj => store_apart os p g h k j hk hj
    obtain ⟨suffix, frame⟩ := ih (fun j hj => valid j (by simp [hj])) scalarState tail live' loaded'
    have current := fetchImage p.entry s.mem loaded ⟨i, hword⟩
    rw [← pc] at current
    have notRet : s.pc ≠ p.returnPC := pc ▸ observed_not_return os p g outside hi
    change Executes p.entry p.returnPC (rows.map (expectedObservation p)) (scalar p.entry s i) t at suffix
    rw [← machine] at suffix
    have fetched := Executes.step live notRet current suffix
    change Executes p.entry p.returnPC (observation (instructions[i]'(by exact hi)) s :: rows.map (expectedObservation p)) s t at fetched
    rw [obs] at fetched
    exact ⟨fetched, preservation_trans keep frame⟩

end Quic.RxLimits.ARM64
