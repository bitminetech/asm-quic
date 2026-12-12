import Proofs.QuicAllocSlotRISCV64Bytes
import Proofs.QuicPut24Contract

namespace Quic.AllocSlot.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Equal Region)
open Quic.Put24.Contract (Load)

private theorem event_permitted (p : Public) (v : (Region.mk p.entry imageBytes.length).Valid)
    (i : Nat) (bound : i + 4 ≤ imageBytes.length) (data : Option (Access × Address × Nat))
    (valid : match data with
      | none => True
      | some (.read, a, w) => RegionFits p.tableRegion a w ∨ RegionFits ⟨p.countPtr, 8⟩ a w ∨
        RegionFits ⟨p.stridePtr, 8⟩ a w ∨ RegionFits ⟨p.stack, 0⟩ a w
      | some (.write, a, w) => RegionFits p.tableRegion a w ∨ RegionFits p.outputRegion a w) :
    permitted p imageBytes.length 0 (event p i data) :=
  ⟨fitsOffset v bound (show 0 < 4 by decide), valid⟩

private theorem scan_permitted (p : Public) (lease : Leases p imageBytes.length 0)
    (start fuel : Nat) (fit : start + fuel ≤ p.count) (e : Event)
    (member : e ∈ scanTrace p start fuel) : permitted p imageBytes.length 0 e := by
  induction fuel generalizing start with
  | zero => exact False.elim (List.not_mem_nil member)
  | succ fuel ih =>
    change e ∈ skipTrace p start ++ scanTrace p (start + 1) fuel at member
    rcases List.mem_append.mp member with h | h
    · have v := lease.valid ⟨p.entry, imageBytes.length⟩ (by simp)
      have table := lease.valid p.tableRegion (by simp)
      have wide : 8 ≤ p.stride := by rcases lease.stride with h | h <;> omega
      have extent : start * p.stride + 4 + 4 ≤ p.tableRegion.size :=
        slotExtent (by omega : start < p.count) (by omega)
      have used : RegionFits p.tableRegion (p.table + BitVec.ofNat 64 (start * p.stride) + 4) 4 := by
        rw [show (4 : Address) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact fitsOffset table extent (by decide)
      simp only [skipTrace, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · exact event_permitted p v 12 (by decide) none trivial
      · exact event_permitted p v 16 (by decide) _ (Or.inl used)
      · exact event_permitted p v 20 (by decide) none trivial
      · exact event_permitted p v 24 (by decide) none trivial
      · exact event_permitted p v 28 (by decide) none trivial
      · exact event_permitted p v 32 (by decide) none trivial
    · exact ih (start + 1) (by omega) h

private theorem success_permitted (p : Public) (lease : Leases p imageBytes.length 0)
    (offset : Nat) (slotFit : offset + p.stride ≤ p.tableRegion.size)
    (e : Event) (member : e ∈ successTrace p offset) : permitted p imageBytes.length 0 e := by
  let slot := p.table + BitVec.ofNat 64 offset
  have v := lease.valid ⟨p.entry, imageBytes.length⟩ (by simp)
  have table := lease.valid p.tableRegion (by simp)
  have wide := supportedStride_words lease.stride
  have fit (j w : Nat) (ok : j + w ≤ p.stride) (pos : 0 < w) :
      RegionFits p.tableRegion (slot + BitVec.ofNat 64 j) w := by
    unfold slot
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact fitsOffset table (by omega) pos
  have gen : RegionFits p.tableRegion slot 4 := by simpa using fit 0 4 (by omega) (by decide)
  have use : RegionFits p.tableRegion (slot + 4) 4 := fit 4 4 (by omega) (by decide)
  simp only [successTrace, List.mem_append] at member
  rcases member with (h | h) | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact event_permitted p v 12 (by decide) none trivial
    · exact event_permitted p v 16 (by decide) _ (Or.inl use)
    · exact event_permitted p v 20 (by decide) none trivial
    · exact event_permitted p v 36 (by decide) _ (Or.inl gen)
    · exact event_permitted p v 40 (by decide) none trivial
    · exact event_permitted p v 44 (by decide) _ (Or.inl gen)
    · exact event_permitted p v 48 (by decide) none trivial
    · exact event_permitted p v 52 (by decide) _ (Or.inl use)
  · obtain ⟨i, ib, ev⟩ := List.mem_flatMap.mp h
    have lt : i < p.stride / 8 - 1 := by
      simpa using ib
    have wr := fit (8 * (i + 1)) 8 (by omega) (by decide)
    simp only [zeroTrace, List.mem_cons, List.not_mem_nil, or_false] at ev
    rcases ev with rfl | rfl | rfl | rfl | rfl
    · exact event_permitted p v 56 (by decide) none trivial
    · exact event_permitted p v 60 (by decide) none trivial
    · exact event_permitted p v 64 (by decide) _ (Or.inl wr)
    · exact event_permitted p v 68 (by decide) none trivial
    · exact event_permitted p v 72 (by decide) none trivial
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact event_permitted p v 76 (by decide) none trivial
    · exact event_permitted p v 80 (by decide) _ (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩)
    · exact event_permitted p v 84 (by decide) none trivial
    · exact event_permitted p v 88 (by decide) none trivial

private theorem trace_permitted (p : Public) (mem : Bytes) (lease : Leases p imageBytes.length 0)
    (selected : p.selected = select (tableBytes mem p.table.toNat) p.count p.stride)
    (e : Event) (member : e ∈ trace p) : permitted p imageBytes.length 0 e := by
  have v := lease.valid ⟨p.entry, imageBytes.length⟩ (by simp)
  unfold trace at member
  simp only [List.mem_append] at member
  rcases member with (h | h) | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact event_permitted p v 0 (by decide) _ (Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩))
    · exact event_permitted p v 4 (by decide) _
        (Or.inr (Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)))
    · exact event_permitted p v 8 (by decide) none trivial
  · exact scan_permitted p lease 0 _ (by simpa using skipCount_le p mem selected lease.stride) _ h
  · cases sel : p.selected with
    | none =>
      rw [sel] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact event_permitted p v 12 (by decide) none trivial
      · exact event_permitted p v 92 (by decide) none trivial
      · exact event_permitted p v 96 (by decide) none trivial
    | some offset =>
      rw [sel] at h
      obtain ⟨_, _, _, extent⟩ := selectedExtent mem selected sel
      exact success_permitted p lease offset extent e h

private theorem scanLength (p : Public) (index n : Nat) : (scanTrace p index n).length = 6 * n := by
  induction n generalizing index with
  | zero => rfl
  | succ n ih => simp [scanTrace, skipTrace, ih]; omega

private theorem zeroLength (p : Public) (slot : Address) (l : List Nat) :
    (l.flatMap (zeroTrace p slot)).length = 5 * l.length := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp [zeroTrace]; omega

private theorem traceBound (p : Public) (mem : Bytes) (lease : Leases p imageBytes.length 0)
    (selected : p.selected = select (tableBytes mem p.table.toNat) p.count p.stride) :
    (trace p).length ≤ 7 * p.count + 1600 := by
  have runs := skipCount_le p mem selected lease.stride
  have words := (supportedStride_words lease.stride).2.2
  unfold trace
  rw [List.length_append, List.length_append, scanLength]
  cases sel : p.selected with
  | none =>
    simp at runs ⊢
    omega
  | some offset =>
    have bound : offset / p.stride ≤ p.count := by
      simpa [sel] using (skipCount_le p mem selected lease.stride)
    simp only [successTrace, Option.map_some, Option.getD_some, List.length_append, zeroLength,
      List.length_reverse, List.length_range, List.length_cons, List.length_nil] at runs ⊢
    omega


private theorem ordinary_site (p : Public) (l : Leases p imageBytes.length 0) (off : Nat)
    (h : off ∈ sites) : (Region.mk p.entry imageBytes.length).Contains (address p.entry off) := by
  have v := l.valid ⟨p.entry, imageBytes.length⟩ (by simp)
  have span := (image_extent off h).2.1
  exact (by
    simpa [address] using subregionAccess v (fitsOffset v (k := off) (w := 1)
      (by change off + 1 ≤ imageBytes.length; omega) (by decide)) (k := 0) (by decide))

private theorem site_eq {base : Address} {i j : Nat} (hi : i ∈ sites) (hj : j ∈ sites)
    (h : address base i = address base j) : i = j := by
  have lt : imageBytes.length < 2^64 := by decide
  have il := (image_extent i hi).2.1
  have jl := (image_extent j hj).2.1
  have eq : BitVec.ofNat 64 i = BitVec.ofNat 64 j := by
    unfold address at h
    simpa only [BitVec.add_comm base, BitVec.add_sub_cancel] using congrArg (fun x : Address => x - base) h
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega : j < 2^64)] using congrArg BitVec.toNat eq

private theorem unique_return {p : Public} {s t u : RAMMachine} {xs ys : List Event}
    (lease : Leases p imageBytes.length 0)
    (a : Steps p.entry xs s t) (b : Steps p.entry ys s u)
    (ret : t.regs.get? .PC = some p.continuation) (ret' : u.regs.get? .PC = some p.continuation) :
    xs = ys ∧ t = u := by
  induction a generalizing u ys with
  | nil s =>
    cases b with
    | nil => exact ⟨rfl, rfl⟩
    | next site pc _ _ =>
      have eq := Option.some.inj (ret.symm.trans pc)
      exact False.elim (lease.returnOutside (eq.symm ▸ ordinary_site p lease _ site))
  | @next src mid _ i _ si pc executed _ ih =>
    cases b with
    | nil =>
      have eq := Option.some.inj (ret'.symm.trans pc)
      exact False.elim (lease.returnOutside (eq.symm ▸ ordinary_site p lease _ si))
    | @next _ mid' _ j _ sj pc' executed' rest' =>
      have eq : address p.entry i = address p.entry j := Option.some.inj (pc.symm.trans pc')
      cases site_eq si sj eq
      have same : mid = mid' := (EStateM.Result.ok.injEq ..).mp (executed.symm.trans executed') |>.2
      subst mid'
      obtain ⟨rfl, rfl⟩ := ih rest' ret ret'
      exact ⟨rfl, rfl⟩

private theorem noOutside {p : Public} {s t : RAMMachine} {events : List Event}
    (run : Steps p.entry events s t) :
    (events.filterMap fun e =>
      if e.pc ∈ sites.map (address p.entry)
      then none else some Quic.Put24.Contract.ExternalAction.os) = [] := by
  induction run with
  | nil => rfl
  | @next src _ _ i _ site _ _ _ ih =>
    have atSite : (observe (p.entry + BitVec.ofNat 64 i) i src).pc ∈ sites.map (address p.entry) :=
      List.mem_map.mpr ⟨i, site, rfl⟩
    simp only [List.filterMap_cons, atSite, if_true, ih]

private theorem post (load : Load .linuxRV) (a : Invocation) (t : registered.Final) (events : List Event)
    (entry : LoadedEntry load a) (run : registered.run load a events t) :
    let p := key load.actualEntry a
    events = trace p ∧ reg t.2 .x10 = (status p.selected).toBitVec ∧
      bytes t.1 t.2 = referenceBytes (bytes a a.initial) p ∧ registered.returned load a t := by
  let p := key load.actualEntry a
  rcases t with ⟨view, t⟩
  obtain ⟨rfl, steps, ret⟩ := run
  obtain ⟨_, _, _, _, continuation, _⟩ := entry.linked
  obtain ⟨u, expected, pc, result, memory, frame⟩ := callExists entry
  have ret' : t.regs.get? .PC = some p.continuation := by rw [continuation]; exact ret
  have pc' : u.regs.get? .PC = some p.continuation := by rw [continuation]; exact pc
  obtain ⟨eventsEq, finalEq⟩ := unique_return (p := p) entry.leases steps expected ret' pc'
  subst t
  refine ⟨eventsEq, result, (bytes_mem_congr memory).trans
    (finalMemory_bytes entry p rfl (by simp only [p, key, publicKey])), pc, ?_, frame⟩
  exact (frame.1 .x1 (by simp [ScratchRegister])).symm.trans entry.link
set_option maxHeartbeats 3000000 in
private theorem baseline : Equal (requirements registered) := by
  have statusProof : Executions registered (fun l s _ t =>
      reg t.2 .x10 = (status (key l.actualEntry s).selected).toBitVec) :=
    fun l s events t h run => (post l s t events h run).2.1
  have outputProof : ByteResult registered :=
    fun l s events t h run => (post l s t events h run).2.2.1
  have abiProof : Executions registered (fun l s _ t => registered.returned l s t) := by
    intro l s events t h run
    exact (post l s t events h run).2.2.2
  have rollbackProof : Rollback registered := by
    intro l s events t entry run fail
    rw [outputProof l s events t entry run]
    exact reference_failure _ _ fail
  have frameProof : Frame registered := by
    intro l s events t entry run address outside
    rw [outputProof l s events t entry run]
    exact reference_frame _ _ _ outside
  have traceProof : Trace registered := by
    intro l s es t h run
    dsimp only [registered]
    exact (post l s t es h run).1
  have dataProof : Executions registered (fun l s es _ =>
      ∀ e ∈ es, permitted (key l.actualEntry s) imageBytes.length 0 e) := by
    intro l s es t h run e member
    let p := key l.actualEntry s
    have selected : p.selected = select (tableBytes (bytes s s.initial) p.table.toNat) p.count p.stride := by
      simp only [p, key, publicKey]
    have eq := (post l s t es h run).1
    have member' : e ∈ trace p := Eq.mp (congrArg (fun xs : List Event => e ∈ xs) eq) member
    exact trace_permitted p (bytes s s.initial) h.leases selected e member'
  have existsProof : ∀ l s, LoadedEntry l s → ∃ es t, registered.run l s es t := by
    intro l s h
    obtain ⟨t, run, pc, _⟩ := callExists h
    exact ⟨_, (s, t), rfl, run, pc⟩
  have boundsProof : Executions registered (fun l s es _ =>
      es.length ≤ 7 * (key l.actualEntry s).count + 1600) := by
    intro l s es t h run
    let p := key l.actualEntry s
    have selected : p.selected = select (tableBytes (bytes s s.initial) p.table.toNat) p.count p.stride := by
      simp only [p, key, publicKey]
    have eq := (post l s t es h run).1
    have bound := traceBound p (bytes s s.initial) h.leases selected
    exact Eq.mpr (congrArg (fun xs : List Event => xs.length ≤ 7 * p.count + 1600) eq) bound
  have effectsProof : Executions registered (fun l _ es _ => registered.externalActions l es = []) :=
    fun l s es t h run => noOutside (p := key l.actualEntry s) run.2.1
  have independentProof : Executions registered (fun l s _ t =>
      let p := key l.actualEntry s
      ∀ offset, p.selected = some offset → ∀ j, j < 8 →
        bytes t.1 t.2 (p.output.toNat + j) = (EthLib.Base.ByteOrder.toLE 8 offset).getD j 0) := by
    intro l s es t h run
    dsimp only
    intro offset sel j jLt
    let p := key l.actualEntry s
    have out := (post l s t es h run).2.2.1
    have eq := congrFun out (p.output.toNat + j)
    exact eq.trans (reference_offset (bytes s s.initial) p offset sel j jLt)
  have timingProof : Executions registered (fun l s es _ =>
      ∀ cost retire, es.length * retire + (es.map cost).sum =
        (trace (key l.actualEntry s)).length * retire + ((trace (key l.actualEntry s)).map cost).sum) := by
    intro l s es t h run cost retire
    rw [(post l s t es h run).1]
  constructor
  · exact statusProof
  · intro l s es t h run
    exact (statusProof l s es t h run).trans (ref_status _)
  · exact outputProof
  · exact independentProof
  · exact rollbackProof
  · exact ⟨rollbackProof, outputProof⟩
  · exact ⟨frameProof, dataProof⟩
  · exact ⟨⟨frameProof, dataProof⟩, effectsProof⟩
  · exact ⟨⟨existsProof, boundsProof⟩, effectsProof⟩
  · exact effectsProof
  · exact effectsProof
  · exact effectsProof
  · exact effectsProof
  · exact effectsProof
  · exact ⟨Quic.Put24.Contract.direct_target_after_slide _, abiProof⟩
  · exact ⟨⟨frameProof, dataProof⟩, effectsProof⟩
  · exact effectsProof
  · exact ⟨existsProof, boundsProof⟩
  · exact ⟨⟨existsProof, boundsProof⟩, effectsProof⟩
  · exact ⟨outputProof, frameProof⟩
  · simpa only [requirements, Quic.Put24.Contract.requirements] using traceProof
  · simpa only [requirements, Quic.Put24.Contract.requirements] using traceProof
  · simpa only [requirements, Quic.Put24.Contract.requirements, registered] using timingProof
  · exact ⟨outputProof, frameProof⟩
  · simpa only [requirements, Quic.Put24.Contract.requirements, registered] using timingProof
  · exact effectsProof
  · exact ⟨rollbackProof, effectsProof⟩
  · exact effectsProof
  · exact effectsProof

theorem linux_equal : LinuxExpected := baseline

end Quic.AllocSlot.RISCV64
