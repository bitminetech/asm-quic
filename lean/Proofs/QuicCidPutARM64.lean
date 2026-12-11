import Proofs.QuicCidPutARM64Loop

namespace Quic.CidPut.ARM64

open Arm64 Contract Quic.Baseline
open Quic.Copy (address Inside Copied)
open Quic.Put24.Contract (Load)

theorem deterministic {entry : BitVec 64} {s a b : State} {xs ys : List Access}
    (left : Executes entry xs s a) (right : Executes entry ys s b)
    (same : xs.length = ys.length) : xs = ys ∧ a = b := by
  induction left generalizing b ys with
  | stop =>
    cases right with
    | stop => exact ⟨rfl, rfl⟩
    | next => cases same
  | next _ loaded rest ih =>
    cases right with
    | stop => cases same
    | next _ loaded' rest' =>
      rw [loaded] at loaded'
      cases loaded'
      obtain ⟨traceSame, result⟩ := ih rest' (by simpa using same)
      exact ⟨congrArg _ traceSame, result⟩


theorem replay {os : OS} {load : Load os.profile} {s : State} (h : Entry load s) :
    ∃ out : State, Executes load.actualEntry (trace (key load s)) s out ∧
      abi load s out ∧ ambient out = ambient s ∧
      Copied (setupMemory s 4).read8 out.mem.read8
        (address (s.readReg64 .x2) 8) (s.readReg64 .x0) (key load s).count := by
  obtain ⟨out, run, specs⟩ := repeatLoop h 0 _ (Nat.zero_add _) (initialLoop h)
  exact ⟨out, by rw [trace, List.append_assoc]; exact setupExec h run, specs⟩

theorem observed {os : OS} {load : Load os.profile} {s : State} {t : State}
    (h : Entry load s) (run : Executes load.actualEntry (trace (key load s)) s t) :
    abi load s t ∧ ambient t = ambient s ∧
      Copied (setupMemory s 4).read8 t.mem.read8
        (address (s.readReg64 .x2) 8) (s.readReg64 .x0) (key load s).count := by
  obtain ⟨out, actual, post⟩ := replay h
  exact (deterministic actual run rfl).2 ▸ post


private theorem initializedFrame {os : OS} {load : Load os.profile} {s : State} (h : Entry load s)
    (a : BitVec 64) (outside : ¬ Inside (s.readReg64 .x2) 32 a) :
    (setupMemory s 4).read8 a = s.mem.read8 a := by
  apply setupFrame
  intro i hi eq
  exact outside (eq ▸ insideOf h.geometry.dstValid hi)

theorem record (os : OS) : RecordResult (model os) := by
  intro load s t h run
  have obs := observed h run
  let p := key load s
  refine ⟨h.geometry.countBound, ?_⟩
  have source : ∀ i, i < p.count →
      (setupMemory s 4).read8 (address p.src i) = s.mem.read8 (address p.src i) := by
    intro i hi
    exact initializedFrame h _ (fun written => h.geometry.separatedSource _ written
      (insideOf h.geometry.srcValid hi))
  have lengths : ∀ i, i < 8 → (setupMemory s 4).read8 (address p.dst i) =
      ((BitVec.ofNat 64 p.count >>> (8 * i)).setWidth 8) := by
    intro i hi
    simpa [hi, p, key] using initializedByte s h.geometry.dstValid 4 i (by decide) (by omega)
  have zeros : ∀ i, 8 ≤ i → i < 32 → (setupMemory s 4).read8 (address p.dst i) = 0 := by
    intro i hlo hhi
    simpa [Nat.not_lt.mpr hlo] using initializedByte s h.geometry.dstValid 4 i (by decide) hhi
  exact writtenRecord h.geometry.countBound h.geometry.dstValid source lengths zeros
    (initializedFrame h) obs.2.2

private theorem pcBound {os : OS} {p : Public} (g : EntryGeometry os.profile p) (i : Nat)
    (bound : i < 13) : InsideAccess (region p.entry (imageSize os.profile)) (site p.entry i) 4 := by
  have size : imageSize os.profile = 52 := by cases os <;> rfl
  have valid : (region p.entry 52).Valid := by cases os <;> exact g.codeValid
  rw [size]
  exact fitsAt valid (index := 4*i) (width := 4) (by decide) (by omega)

set_option maxHeartbeats 1500000 in
theorem footprint (os : OS) : TraceFootprint (model os) := by
  intro load s h e member
  let p := key load s
  change e ∈ trace p at member
  have dst : (region p.dst 32).Valid := h.geometry.dstValid
  have source : (region p.src p.count).Valid := h.geometry.srcValid
  have small : p.count ≤ 20 := h.geometry.countBound
  change InsideAccess (region p.entry (imageSize os.profile)) e.pc e.width ∧
    AllowsRead os.profile p e.read ∧ AllowsWrite p e.write
  have code (i : Nat) (bound : i < 13) := pcBound h.geometry i bound
  simp only [trace, List.mem_append] at member
  rcases member with (setup | copied) | tail
  · simp only [setupTrace, List.mem_cons, List.not_mem_nil, or_false] at setup
    rcases setup with eq | eq | eq | eq | eq | eq <;> subst e
    · exact ⟨code 0 (by decide), Or.inr (Or.inl (fitsBase (width := 8) (by decide))), trivial⟩
    · exact ⟨code 1 (by decide), trivial, fitsBase (width := 8) (by decide)⟩
    · exact ⟨code 2 (by decide), trivial, fitsAt dst (index := 8) (width := 8) (by decide) (by decide)⟩
    · exact ⟨code 3 (by decide), trivial, fitsAt dst (index := 16) (width := 8) (by decide) (by decide)⟩
    · exact ⟨code 4 (by decide), trivial, fitsAt dst (index := 24) (width := 8) (by decide) (by decide)⟩
    · exact ⟨code 5 (by decide), trivial, trivial⟩
  · obtain ⟨i, hi, access⟩ := List.mem_flatMap.mp copied
    have hn : i < p.count := List.mem_range.mp hi
    simp only [transfer, Nat.zero_add, List.mem_cons, List.not_mem_nil, or_false] at access
    rcases access with eq | eq | eq | eq | eq <;> subst e
    · exact ⟨code 6 (by decide), trivial, trivial⟩
    · exact ⟨code 7 (by decide), Or.inl (fitsAt source (index := i) (width := 1) (by decide) (by omega)), trivial⟩
    · exact ⟨code 8 (by decide), trivial, fitsAt dst (index := 8+i) (width := 1) (by decide) (by omega)⟩
    · exact ⟨code 9 (by decide), trivial, trivial⟩
    · exact ⟨code 10 (by decide), trivial, trivial⟩
  · simp only [suffix, List.mem_cons, List.not_mem_nil, or_false] at tail
    rcases tail with eq | eq | eq <;> subst e
    · exact ⟨code 6 (by decide), trivial, trivial⟩
    · exact ⟨code 11 (by decide), trivial, trivial⟩
    · exact ⟨code 12 (by decide), trivial, trivial⟩

private theorem interaction (os : OS) : Interaction (model os) := by
  intro load s _
  let p := key load s
  change InternalActions ((List.range 13).map (site p.entry)) (trace p) = []
  apply List.filterMap_eq_nil_iff.mpr
  intro e member
  have known (i : Nat) (bound : i < 13) : site p.entry i ∈ ((List.range 13).map (site p.entry)) :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr bound, rfl⟩
  apply if_pos
  simp only [trace, List.mem_append] at member
  rcases member with (setup | copied) | tail
  · simp only [setupTrace, List.mem_cons, List.not_mem_nil, or_false] at setup
    rcases setup with eq | eq | eq | eq | eq | eq <;> subst e <;> exact known _ (by decide)
  · obtain ⟨i, _, access⟩ := List.mem_flatMap.mp copied
    simp only [transfer, List.mem_cons, List.not_mem_nil, or_false] at access
    rcases access with eq | eq | eq | eq | eq <;> subst e <;> exact known _ (by decide)
  · simp only [suffix, List.mem_cons, List.not_mem_nil, or_false] at tail
    rcases tail with eq | eq | eq <;> subst e <;> exact known _ (by decide)

private theorem transfersLength (p : Public) (first n : Nat) : (transfers p first n).length = 5*n := by
  induction n generalizing first with
  | zero => rfl
  | succ n ih =>
    rw [transfersSucc, List.length_append, ih]
    simp [transfer]
    omega

theorem equal (os : OS) : Equal (requirements (model os)) := by
  apply equalOf (record := record os) (footprint := footprint os) (interaction := interaction os)
  · intro load s t h run
    exact (observed h run).1.2.2.1
  · intro load s t h run
    exact ⟨(observed h run).1, (observed h run).2.1⟩
  · constructor
    · intro load s h
      obtain ⟨t, run, _⟩ := replay h
      exact ⟨t, run⟩
    · intro load s _
      let p := key load s
      change (trace p).length ≤ 9 + 5*p.count
      simp [trace, setupTrace, suffix, transfersLength]
      omega

theorem linux_equal : LinuxExpected := equal .linux
theorem windows_equal : WindowsExpected := equal .windows
theorem macos_equal : MacosExpected := equal .macos

end Quic.CidPut.ARM64
