import Proofs.QuicRxLimitsX86_64Results

set_option maxHeartbeats 1480000
set_option maxRecDepth 5000

namespace Quic.RxLimits.X86_64
open X86 Baseline

private theorem image_size (os : OS) : imageExtent os.profile = 148 := by cases os <;> rfl

private theorem observed_not_return (os : OS) (p : Public) (g : Geometry os.profile p)
    (outside : ¬ (codeRegion os.profile p).Contains p.returnPC) {i : Nat} (hi : i < 40) :
    site p.entry i ≠ p.returnPC := by
  intro equal
  have positive : 0 < fetchWidth i :=
    (by decide +kernel : ∀ j : Fin 40, 0 < fetchWidth j.val) ⟨i, hi⟩
  apply outside
  rw [← equal]
  simpa [address] using fits_contains _ g.codeValid (observed_site_inside os p g hi) positive

private theorem store_apart (os : OS) (p : Public) (g : Geometry os.profile p)
    {i : Nat} {a : Address} {w : Nat} (wr : (expectedObservation p i).write = some (a,w))
    (k j : Nat) (hk : k < 8) (hj : j < 148) : address p.entry j ≠ address a k := by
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
    (code : ∀ n ∈ offsets, canonical (address p.entry n) = true)
    (retCanonical : canonical p.returnPC = true)
    (rows : List Nat) (valid : ∀ i ∈ rows, i < 40) (s t : Cpu)
    (plan : Plan p rows s t) (live : s.ms = none)
    (loaded : HasImage p.entry s.mem) (ret : t.rip = p.returnPC) :
    Executes p.entry p.returnPC (rows.map (expectedObservation p)) s t ∧ preserved s t := by
  induction rows generalizing s with
  | nil =>
    have eql : s = t := plan
    subst t
    exact ⟨.done s ret, ⟨fun _ _ _ _ _ _ _ => rfl, rfl, rfl, rfl⟩⟩
  | cons i rows ih =>
    obtain ⟨pc, retWord, e, tail⟩ := plan
    have hi := valid i (by simp)
    let j : Fin encodings.length := ⟨i, hi⟩
    have atOffset : s.rip = address p.entry (offset j) := by
      rw [pc]
      simp [site, offset, List.getElem?_eq_getElem (show i < offsets.length from hi), j]
      rfl
    let scalarState := scalar p.entry s i
    have obs : observe (inst j) s = expectedObservation p i := by
      rw [List.getElem?_eq_getElem (show i < encodings.length from hi)] at e
      exact Option.some.inj e
    have machine := scalar_step p.entry s j atOffset live code (by rw [retWord]; exact retCanonical)
    have keep := scalar_preserved p s j
    have live' : scalarState.ms = none := (congrArg Cpu.ms keep.2.2.2).trans live
    have loaded' : HasImage p.entry scalarState.mem := by
      change HasImage p.entry (scalar p.entry s i).mem
      rw [scalar_mem p s j obs]
      split
      · exact loaded
      · rename_i a w h
        apply keepImage _ _ _ _ loaded
        exact fun k hk j hj => store_apart os p g h k j hk hj
    obtain ⟨suffix, frame⟩ := ih (fun j hj => valid j (by simp [hj])) scalarState tail live' loaded'
    have current := fetchImage p.entry s j loaded atOffset
    have notRet : s.rip ≠ p.returnPC := pc ▸ observed_not_return os p g outside hi
    change Executes p.entry p.returnPC (rows.map (expectedObservation p)) (scalar p.entry s i) t at suffix
    rw [← machine] at suffix
    have fetched := Executes.next live notRet current suffix
    rw [obs] at fetched
    exact ⟨fetched, preservation_trans keep frame⟩

end Quic.RxLimits.X86_64
