import Proofs.QuicAllocSlotX86Bytes
import Proofs.QuicPut24Contract

namespace Quic.AllocSlot.X86_64
open X86 Quic.Baseline Registered
open Quic.Put24.Contract (Load)

private theorem event_permitted (p : Public) (v : (Region.mk p.entry image.length).Valid)
    (i : Nat) (bound : i + width i ≤ image.length ∧ 0 < width i) (data : Option (Access × Val × Nat))
    (valid : match data with
      | none => True
      | some (.read, a, w) => RegionFits p.tableRegion a w ∨ RegionFits ⟨p.countPtr, 8⟩ a w ∨
        RegionFits ⟨p.stridePtr, 8⟩ a w ∨ RegionFits ⟨p.stack, 8⟩ a w
      | some (.write, a, w) => RegionFits p.tableRegion a w ∨ RegionFits p.outputRegion a w) :
    permitted p image.length 8 (event p i data) :=
  ⟨fitsOffset v bound.1 bound.2, valid⟩

private theorem scan_permitted (p : Public) (lease : Leases p image.length 8)
    (start fuel : Nat) (fit : start + fuel ≤ p.count) (e : Event)
    (member : e ∈ scanTrace p start fuel) : permitted p image.length 8 e := by
  induction fuel generalizing start with
  | zero => exact False.elim (List.not_mem_nil member)
  | succ fuel ih =>
    change e ∈ skipTrace p start ++ scanTrace p (start+1) fuel at member
    rcases List.mem_append.mp member with h | h
    · have v := lease.valid ⟨p.entry, image.length⟩ (by simp)
      have table := lease.valid p.tableRegion (by simp)
      have wide : 8 ≤ p.stride := by rcases lease.stride with h | h <;> omega
      have extent : start * p.stride + 4 + 4 ≤ p.tableRegion.size :=
        slotExtent (by omega : start < p.count) (by omega)
      have used : RegionFits p.tableRegion (p.table + BitVec.ofNat 64 (start * p.stride) + 4) 4 := by
        rw [show (4 : Val) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact fitsOffset table extent (by decide)
      simp only [skipTrace, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact event_permitted p v 9 (by decide) none trivial
      · exact event_permitted p v 12 (by decide) none trivial
      · exact event_permitted p v 14 (by decide) _ (Or.inl used)
      · exact event_permitted p v 19 (by decide) none trivial
      · exact event_permitted p v 21 (by decide) none trivial
      · exact event_permitted p v 24 (by decide) none trivial
      · exact event_permitted p v 27 (by decide) none trivial
    · exact ih (start+1) (by omega) h

private theorem success_permitted (p : Public) (lease : Leases p image.length 8)
    (offset : Nat) (slotFit : offset + p.stride ≤ p.tableRegion.size)
    (e : Event) (member : e ∈ successTrace p offset) : permitted p image.length 8 e := by
  let slot := p.table + BitVec.ofNat 64 offset
  have v := lease.valid ⟨p.entry, image.length⟩ (by simp)
  have table := lease.valid p.tableRegion (by simp)
  have wide := supportedStride_words lease.stride
  have fit (j w : Nat) (ok : j + w ≤ p.stride) (pos : 0 < w) :
      RegionFits p.tableRegion (slot + BitVec.ofNat 64 j) w := by
    unfold slot
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact fitsOffset table (by omega) pos
  have gen : RegionFits p.tableRegion slot 4 := by simpa using fit 0 4 (by omega) (by decide)
  have use : RegionFits p.tableRegion (slot+4) 4 := fit 4 4 (by omega) (by decide)
  simp only [successTrace, List.mem_append] at member
  rcases member with (h | h) | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact event_permitted p v 9 (by decide) none trivial
    · exact event_permitted p v 12 (by decide) none trivial
    · exact event_permitted p v 14 (by decide) _ (Or.inl use)
    · exact event_permitted p v 19 (by decide) none trivial
    · exact event_permitted p v 29 (by decide) _ (Or.inl gen)
    · exact event_permitted p v 32 (by decide) none trivial
    · exact event_permitted p v 34 (by decide) _ (Or.inl gen)
    · exact event_permitted p v 37 (by decide) _ (Or.inl use)
  · obtain ⟨i, ib, ev⟩ := List.mem_flatMap.mp h
    have lt : i < p.stride / 8 - 1 := by
      simpa using ib
    have wr := fit (8*(i+1)) 8 (by omega) (by decide)
    simp only [zeroTrace, List.mem_cons, List.not_mem_nil, or_false] at ev
    rcases ev with rfl | rfl | rfl | rfl
    · exact event_permitted p v 45 (by decide) none trivial
    · exact event_permitted p v 49 (by decide) _ (Or.inl wr)
    · exact event_permitted p v 57 (by decide) none trivial
    · exact event_permitted p v 61 (by decide) none trivial
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact event_permitted p v 63 (by decide) none trivial
    · exact event_permitted p v 66 (by decide) _ (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩)
    · exact event_permitted p v 69 (by decide) none trivial
    · exact event_permitted p v 71 (by decide) _ (Or.inr (Or.inr (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩)))

private theorem trace_permitted (p : Public) (mem : Bytes) (lease : Leases p image.length 8)
    (selected : p.selected = select (tableBytes mem p.table.toNat) p.count p.stride)
    (e : Event) (member : e ∈ trace p) : permitted p image.length 8 e := by
  have v := lease.valid ⟨p.entry, image.length⟩ (by simp)
  unfold trace at member
  simp only [List.mem_append] at member
  rcases member with (h | h) | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact event_permitted p v 0 (by decide) _ (Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩))
    · exact event_permitted p v 3 (by decide) _
        (Or.inr (Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)))
    · exact event_permitted p v 6 (by decide) none trivial
  · exact scan_permitted p lease 0 _ (by simpa using skipCount_le p mem selected lease.stride) _ h
  · cases sel : p.selected with
    | none =>
      rw [sel] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact event_permitted p v 9 (by decide) none trivial
      · exact event_permitted p v 12 (by decide) none trivial
      · exact event_permitted p v 72 (by decide) none trivial
      · exact event_permitted p v 77 (by decide) _
          (Or.inr (Or.inr (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩)))
    | some offset =>
      rw [sel] at h
      obtain ⟨_, _, _, extent⟩ := selectedExtent mem selected sel
      exact success_permitted p lease offset extent e h

private theorem scanLength (p : Public) (index n : Nat) : (scanTrace p index n).length = 7*n := by
  induction n generalizing index with
  | zero => rfl
  | succ n ih => simp [scanTrace, skipTrace, ih]; omega

private theorem zeroLength (p : Public) (slot : Val) (l : List Nat) :
    (l.flatMap (fun i => zeroTrace p slot (i+1))).length = 4*l.length := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp [zeroTrace]; omega

private theorem traceBound (p : Public) (mem : Bytes) (lease : Leases p image.length 8)
    (selected : p.selected = select (tableBytes mem p.table.toNat) p.count p.stride) :
    (trace p).length ≤ 7*p.count + 1600 := by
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

private theorem noOutside {p : Public} {s t : Cpu} {events : List Event}
    (run : Steps p.entry events s t) :
    (events.filterMap fun e =>
      if e.pc ∈ sites.map (addr p.entry)
      then none else some Quic.Put24.Contract.ExternalAction.os) = [] := by
  induction run with
  | nil => rfl
  | @next src _ i _ _ site _ _ _ _ ih =>
    have atSite : (observe p.entry i src).pc ∈ sites.map (addr p.entry) :=
      List.mem_map.mpr ⟨i, site, rfl⟩
    simp only [List.filterMap_cons, atSite, if_true, ih]

private theorem post {os : OS} (load : Load os.profile) (s t : Cpu) (events : List Event)
    (entry : LoadedEntry load s) (run : (registered os).run load s events t) :
    let p := key load.actualEntry s
    events = trace p ∧ t.regs.rax = (status p.selected).toBitVec ∧
      bytes t.mem = referenceBytes (bytes s.mem) p ∧ (registered os).returned load s t := by
  let p := key load.actualEntry s
  obtain ⟨edge, member, ⟨en, call, continuation, valid, disjoint, out, receipt⟩⟩ := entry.linked
  obtain ⟨u, steps, pc, result, sp, memory, frame⟩ := callExists load s entry
  have ret := run.2.trans continuation.symm
  obtain ⟨eventsEq, finalEq⟩ := unique_return (p := p) entry.leases run.1 steps ret pc
  subst t
  refine ⟨eventsEq, result, ?_, pc.trans continuation, sp, frame.1.trans entry.live, frame.2⟩
  rw [memory]
  exact finalMemory_bytes p s.mem entry.leases (by simp only [p, key, publicKey])

set_option maxHeartbeats 3000000 in
private theorem baseline (os : OS) : Equal (requirements (registered os)) := by
  have statusProof : Executions (registered os) (fun l s _ t =>
      t.regs.rax = (status (key l.actualEntry s).selected).toBitVec) :=
    fun l s events t h run => (post (os := os) l s t events h run).2.1
  have outputProof : ByteResult (registered os) :=
    fun l s events t h run => (post (os := os) l s t events h run).2.2.1
  have abiProof : Executions (registered os) (fun l s _ t => (registered os).returned l s t) := by
    intro l s events t h run
    exact (post (os := os) l s t events h run).2.2.2
  have rollbackProof : Rollback (registered os) := by
    intro l s events t entry run fail
    rw [outputProof l s events t entry run]
    exact reference_failure _ _ fail
  have frameProof : Frame (registered os) := by
    intro l s events t entry run address outside
    rw [outputProof l s events t entry run]
    exact reference_frame _ _ _ outside
  have traceProof : Trace (registered os) := by
    intro l s es t h run
    dsimp only [registered]
    exact (post (os := os) l s t es h run).1
  have dataProof : Executions (registered os) (fun l s es _ =>
      ∀ e ∈ es, permitted (key l.actualEntry s) image.length 8 e) := by
    intro l s es t h run e member
    let p := key l.actualEntry s
    have selected : p.selected = select (tableBytes (bytes s.mem) p.table.toNat) p.count p.stride := by
      simp only [p, key, publicKey]
    have eq := (post (os := os) l s t es h run).1
    have member' : e ∈ trace p := Eq.mp (congrArg (fun xs : List Event => e ∈ xs) eq) member
    exact trace_permitted p (bytes s.mem) h.leases selected e member'
  have existsProof : ∀ l s, LoadedEntry l s → ∃ es t, (registered os).run l s es t := by
    intro l s h
    obtain ⟨t, run, pc, _⟩ := callExists l s h
    obtain ⟨edge, mem, _, _, continuation, _⟩ := h.linked
    exact ⟨_, t, run, pc.trans continuation⟩
  have boundsProof : Executions (registered os) (fun l s es _ =>
      es.length ≤ 7*(key l.actualEntry s).count + 1600) := by
    intro l s es t h run
    let p := key l.actualEntry s
    have selected : p.selected = select (tableBytes (bytes s.mem) p.table.toNat) p.count p.stride := by
      simp only [p, key, publicKey]
    have eq := (post (os := os) l s t es h run).1
    have bound := traceBound p (bytes s.mem) h.leases selected
    exact Eq.mpr (congrArg (fun xs : List Event => xs.length ≤ 7*p.count + 1600) eq) bound
  have effectsProof : Executions (registered os) (fun l _ es _ => (registered os).externalActions l es = []) :=
    fun l s es t h run => noOutside (p := key l.actualEntry s) run.1
  have independentProof : Executions (registered os) (fun l s _ t =>
      let p := key l.actualEntry s
      ∀ offset, p.selected = some offset → ∀ j, j < 8 →
        bytes t.mem (p.output.toNat + j) = (EthLib.Base.ByteOrder.toLE 8 offset).getD j 0) := by
    intro l s es t h run
    dsimp only
    intro offset sel j jLt
    let p := key l.actualEntry s
    have out := (post (os := os) l s t es h run).2.2.1
    have eq := congrFun out (p.output.toNat + j)
    exact eq.trans (reference_offset (bytes s.mem) p offset sel j jLt)
  have timingProof : Executions (registered os) (fun l s es _ =>
      ∀ cost retire, es.length * retire + (es.map cost).sum =
        (trace (key l.actualEntry s)).length * retire + ((trace (key l.actualEntry s)).map cost).sum) := by
    intro l s es t h run cost retire
    rw [(post (os := os) l s t es h run).1]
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

theorem linux_equal : LinuxExpected := baseline .linux
theorem macos_equal : MacosExpected := baseline .macos
theorem windows_equal : WindowsExpected := baseline .windows

end Quic.AllocSlot.X86_64
