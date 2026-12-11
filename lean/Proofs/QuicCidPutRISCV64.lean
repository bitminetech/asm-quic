import Proofs.QuicCidPutRISCV64Loop

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Quic.CidPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Equal)
open Contract
open Quic.Copy (address Inside Copied)
open Quic.Put24.Contract (Load)

theorem deterministic {p : Public} {s t u : RAMMachine} {one two : List Access}
    (left : Executes p one s t) (right : Executes p two s u)
    (same : one.length = two.length) : t = u := by
  induction left generalizing two u with
  | stop => cases right <;> simp_all
  | step _ _ _ retired _ ih =>
    cases right with
    | stop => simp at same
    | step _ _ _ retired' following =>
      have eq := (EStateM.Result.ok.inj (retired.symm.trans retired')).2
      cases eq
      exact ih following (by simpa using same)

theorem observed {l : Load .linuxRV} {s : Input} {t : RAMMachine} (h : Entry l s)
    (ran : Executes (key l s) (trace (key l s)) s.state t) :
    t.regs.get? .x10 = some 0 ∧
    t.regs.get? .PC = some (continuation l) ∧ t.regs.get? .nextPC = some (continuation l) ∧
    Stable s t ∧
    Copied (view (setupFinal l s) s.physicalAt) (view t s.physicalAt)
      (address s.dst 8) s.src (key l s).count := by
  obtain ⟨out, actual, post⟩ := replay h
  exact deterministic actual ran rfl ▸ post

theorem record : RecordResult model := by
  intro l s t h run
  obtain ⟨map, ran⟩ := run
  have post := observed h ran
  let p := key l s
  refine ⟨h.geometry.countBound, ?_⟩
  have init := (initialCursor h).stable
  have source : ∀ i, i < p.count →
      view (setupFinal l s) s.physicalAt (address p.src i) = view s.state s.physicalAt (address p.src i) := by
    intro i hi
    exact outsideView h init _ (fun written => h.geometry.separatedSource _ written
      (insideOf h.geometry.srcValid hi))
  have lengths : ∀ i, i < 8 → view (setupFinal l s) s.physicalAt (address p.dst i) =
      ((BitVec.ofNat 64 p.count >>> (8 * i)).setWidth 8) := by
    intro i hi
    change view (setupWords l s 4) s.physicalAt (address s.dst i) =
      ((BitVec.ofNat 64 (countWord s).toNat >>> (8 * i)).setWidth 8)
    simpa [hi] using initializedByte h 4 i (by decide) (by omega)
  have zeros : ∀ i, 8 ≤ i → i < 32 → view (setupFinal l s) s.physicalAt (address p.dst i) = 0 := by
    intro i lower upper
    change view (setupWords l s 4) s.physicalAt (address s.dst i) = 0
    simpa [Nat.not_lt.mpr lower] using initializedByte h 4 i (by decide) upper
  change (∀ i : Fin 32, view t.state t.physicalAt (address p.dst i.val) =
    (((reference ⟨p.count, h.geometry.countBound, Quic.Copy.snapshot (view s.state s.physicalAt)
      p.src p.count⟩).2[i]).toBitVec)) ∧
    ∀ a, ¬ (region p.dst 32).Contains a → view t.state t.physicalAt a = view s.state s.physicalAt a
  rw [show t.physicalAt = s.physicalAt from map]
  exact writtenRecord h.geometry.countBound h.geometry.dstValid source lengths zeros
    (fun a outside => outsideView h init a outside) post.2.2.2.2

private theorem safeEvent (p : Public) (g : EntryGeometry .linuxRV p)
    (off : Nat) (member : off ∈ sites) {r w : Option (Address × Nat)}
    (read : AllowsRead .linuxRV p r) (write : AllowsWrite p w) :
    let e := event p off r w
    InsideAccess (region p.entry (imageSize .linuxRV)) e.pc e.width ∧
      AllowsRead .linuxRV p e.read ∧ AllowsWrite p e.write ∧
      e.pc ∈ sites.map (address p.entry) := by
  have valid : (region p.entry 40).Valid := by
    have v := g.codeValid
    change p.entry.toNat + 42 ≤ 2^64 at v
    change p.entry.toNat + 40 ≤ 2^64
    omega
  have access : 0 < fetchWidth off ∧ off + fetchWidth off ≤ 40 := by
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  exact ⟨fitsAt valid access.1 access.2, read, write, List.mem_map.mpr ⟨off, member, rfl⟩⟩

private theorem safeTrace (p : Public) (g : EntryGeometry .linuxRV p) (e : Access)
    (mem : e ∈ trace p) :
    InsideAccess (region p.entry (imageSize .linuxRV)) e.pc e.width ∧
      AllowsRead .linuxRV p e.read ∧ AllowsWrite p e.write ∧
      e.pc ∈ sites.map (address p.entry) := by
  have small : p.count ≤ 20 := g.countBound
  simp only [trace, List.mem_append] at mem
  rcases mem with (setup | copied) | tail
  · simp only [setupTrace, List.mem_cons, List.not_mem_nil, or_false] at setup
    rcases setup with rfl | rfl | rfl | rfl | rfl | rfl
    · exact safeEvent p g 0 (by decide) (.inr (.inl (fitsBase (width := 8) (by decide)))) trivial
    · exact safeEvent p g 2 (by decide) trivial (fitsBase (width := 8) (by decide))
    · exact safeEvent p g 4 (by decide) trivial (fitsAt g.dstValid (index := 8) (width := 8) (by decide) (by decide))
    · exact safeEvent p g 8 (by decide) trivial (fitsAt g.dstValid (index := 16) (width := 8) (by decide) (by decide))
    · exact safeEvent p g 12 (by decide) trivial (fitsAt g.dstValid (index := 24) (width := 8) (by decide) (by decide))
    · exact safeEvent p g 16 (by decide) trivial trivial
  · obtain ⟨i, hi, eventMem⟩ := List.mem_flatMap.mp copied
    have hn : i < p.count := List.mem_range.mp hi
    simp only [transfer, Nat.zero_add, List.mem_cons, List.not_mem_nil, or_false] at eventMem
    rcases eventMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact safeEvent p g 18 (by decide) trivial trivial
    · exact safeEvent p g 20 (by decide) (.inl (fitsAt g.srcValid (width := 1) (by decide) (by omega))) trivial
    · exact safeEvent p g 24 (by decide) trivial (fitsAt g.dstValid (width := 1) (by decide) (by omega))
    · exact safeEvent p g 28 (by decide) trivial trivial
    · exact safeEvent p g 30 (by decide) trivial trivial
    · exact safeEvent p g 32 (by decide) trivial trivial
    · exact safeEvent p g 34 (by decide) trivial trivial
  · simp only [suffix, List.mem_cons, List.not_mem_nil, or_false] at tail
    rcases tail with rfl | rfl | rfl
    · exact safeEvent p g 18 (by decide) trivial trivial
    · exact safeEvent p g 36 (by decide) trivial trivial
    · exact safeEvent p g 38 (by decide) trivial trivial

private theorem footprint : TraceFootprint model := by
  intro l s entry e mem
  have known := safeTrace (key l s) entry.geometry e mem
  exact ⟨known.1, known.2.1, known.2.2.1⟩

private theorem interaction : Interaction model := by
  intro l s entry
  apply List.filterMap_eq_nil_iff.mpr
  intro e mem
  exact if_pos (safeTrace (key l s) entry.geometry e mem).2.2.2

private theorem transfersLength (p : Public) (first n : Nat) : (transfers p first n).length = 7 * n := by
  induction n generalizing first with
  | zero => rfl
  | succ n ih =>
    rw [transfersSucc, List.length_append, ih]
    simp [transfer]
    omega

theorem linux_equal : LinuxExpected := by
  apply equalOf (record := record) (footprint := footprint) (interaction := interaction)
  · intro l s t h run
    change (t.state.regs.get? .x10).getD 1 = 0
    rw [(observed h run.2).1]
    rfl
  · intro l s t h run
    have post := observed h run.2
    exact ⟨⟨post.2.1, post.2.2.1⟩, post.2.2.2.1.1⟩
  · constructor
    · intro l s h
      obtain ⟨t, ran, _⟩ := replay h
      exact ⟨⟨t, s.physicalAt⟩, rfl, ran⟩
    · intro l s _
      change (trace (key l s)).length ≤ 9 + 7 * (key l s).count
      simp [trace, setupTrace, suffix, transfersLength]
      omega

end Quic.CidPut.RISCV64
