import Proofs.QuicCidPutX86Loop
import Proofs.QuicCidPutContract

namespace Quic.CidPut.X86_64

open X86 Contract Quic.Baseline
open Quic.Copy (address Inside Copied)
open Quic.Put24.Contract (Profile Load)

theorem deterministic {entry : Val} {s a b : Cpu} {xs ys : List Access}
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
    ∃ out : Cpu, Executes load.actualEntry (trace (key load s.cpu)) s.cpu out ∧
      abi load s.cpu out ∧ ambient out = ambient s.cpu ∧
      Copied (setupMemory s.cpu 4).read out.mem.read
        (address s.cpu.regs.rdx 8) s.cpu.regs.rdi (key load s.cpu).count := by
  let now := setupState s.cpu 8
  have live : now.ms = none := h.running
  have pc : now.rip = address load.actualEntry 30 := by
    change address s.cpu.rip 30 = _
    rw [h.rip]
  have regs : now.regs = loopRegisters s.cpu 0 (key load s.cpu).count := by
    simp [now, setupState, loopRegisters, key, address]
  have same : ambient now = ambient s.cpu := rfl
  have copied : Copied (setupMemory s.cpu 4).read now.mem.read
      (address s.cpu.regs.rdx 8) s.cpu.regs.rdi 0 :=
    Quic.Copy.copied_zero _ _ _
  obtain ⟨out, run, specs⟩ := repeatLoop h 0 _ (Nat.zero_add _) now live pc regs same copied
  exact ⟨out, by rw [trace, List.append_assoc]; exact setupExec h run, specs⟩

theorem observed {os : OS} {load : Load os.profile} {s : State} {t : Cpu}
    (h : Entry load s) (run : Executes load.actualEntry (trace (key load s.cpu)) s.cpu t) :
    abi load s.cpu t ∧ ambient t = ambient s.cpu ∧
      Copied (setupMemory s.cpu 4).read t.mem.read
        (address s.cpu.regs.rdx 8) s.cpu.regs.rdi (key load s.cpu).count := by
  obtain ⟨out, actual, post⟩ := replay h
  exact (deterministic actual run rfl).2 ▸ post

theorem record (os : OS) : RecordResult (model os) := by
  intro load s t h run
  have obs := observed h run
  let p := key load s.cpu
  refine ⟨h.geometry.countBound, ?_⟩
  have source : ∀ i, i < p.count →
      (setupMemory s.cpu 4).read (address p.src i) = s.cpu.mem.read (address p.src i) := by
    intro i hi
    exact initializedFrame h _ (fun written => h.geometry.separatedSource _ written
      (insideOf h.geometry.srcValid hi))
  have lengths : ∀ i, i < 8 → (setupMemory s.cpu 4).read (address p.dst i) =
      ((BitVec.ofNat 64 p.count >>> (8 * i)).setWidth 8) := by
    intro i hi
    simpa [hi, p, key] using initializedByte s.cpu h.geometry.dstValid 4 i (by decide) (by omega)
  have zeros : ∀ i, 8 ≤ i → i < 32 → (setupMemory s.cpu 4).read (address p.dst i) = 0 := by
    intro i hlo hhi
    simpa [Nat.not_lt.mpr hlo] using initializedByte s.cpu h.geometry.dstValid 4 i (by decide) hhi
  exact writtenRecord h.geometry.countBound h.geometry.dstValid source lengths zeros
    (initializedFrame h) obs.2.2

private theorem x86Geometry {os : OS} {p : Public} (g : EntryGeometry os.profile p) :
    (region p.entry 33).Valid ∧ (region p.stack 8).Valid := by
  cases os <;> exact ⟨g.codeValid, g.stackValid⟩

set_option maxHeartbeats 1500000 in
theorem footprint (os : OS) : TraceFootprint (model os) := by
  intro load s h e member
  let p := key load s.cpu
  change e ∈ trace p at member
  have code : (region p.entry 33).Valid := (x86Geometry h.geometry).1
  have dst : (region p.dst 32).Valid := h.geometry.dstValid
  have source : (region p.src p.count).Valid := h.geometry.srcValid
  have small : p.count ≤ 20 := h.geometry.countBound
  have stackSize : os.profile.stack = 8 := by cases os <;> rfl
  have codeSize : imageSize os.profile = 33 := by cases os <;> rfl
  change InsideAccess (region p.entry (imageSize os.profile)) e.pc e.width ∧
    AllowsRead os.profile p e.read ∧ AllowsWrite p e.write
  rw [codeSize]
  simp only [trace, List.mem_append] at member
  rcases member with (setup | copied) | tail
  · simp only [setupTrace, List.mem_cons, List.not_mem_nil, or_false] at setup
    rcases setup with eq | eq | eq | eq | eq | eq | eq | eq <;> subst e
    · exact ⟨fitsBase (width := 3) (by decide), Or.inr (Or.inl (fitsBase (width := 8) (by decide))), trivial⟩
    · exact ⟨fitsAt code (index := 3) (width := 3) (by decide) (by decide), trivial, fitsBase (width := 8) (by decide)⟩
    · exact ⟨fitsAt code (index := 6) (width := 5) (by decide) (by decide), trivial, trivial⟩
    · exact ⟨fitsAt code (index := 11) (width := 4) (by decide) (by decide), trivial,
        fitsAt dst (index := 8) (width := 8) (by decide) (by decide)⟩
    · exact ⟨fitsAt code (index := 15) (width := 4) (by decide) (by decide), trivial,
        fitsAt dst (index := 16) (width := 8) (by decide) (by decide)⟩
    · exact ⟨fitsAt code (index := 19) (width := 4) (by decide) (by decide), trivial,
        fitsAt dst (index := 24) (width := 8) (by decide) (by decide)⟩
    · exact ⟨fitsAt code (index := 23) (width := 3) (by decide) (by decide), trivial, trivial⟩
    · exact ⟨fitsAt code (index := 26) (width := 4) (by decide) (by decide), trivial, trivial⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp copied
    have hn : i < p.count := List.mem_range.mp hi
    simp only [transfer, Nat.zero_add, AllowsRead, AllowsWrite]
    exact ⟨fitsAt code (index := 30) (width := 2) (by decide) (by decide),
      Or.inl (fitsAt source (index := i) (width := 1) (by decide) (by omega)),
      fitsAt dst (index := 8 + i) (width := 1) (by decide) (by omega)⟩
  · simp only [suffix, List.mem_cons, List.not_mem_nil, or_false] at tail
    rcases tail with eq | eq <;> subst e
    · exact ⟨fitsAt code (index := 30) (width := 2) (by decide) (by decide), trivial, trivial⟩
    · refine ⟨fitsAt code (index := 32) (width := 1) (by decide) (by decide), Or.inr (Or.inr ?_), trivial⟩
      rw [stackSize]
      exact fitsBase (width := 8) (by decide)

private theorem interaction (os : OS) : Interaction (model os) := by
  intro load s h
  let p := key load s.cpu
  change InternalActions ([0,3,6,11,15,19,23,26,30,32].map (address p.entry)) (trace p) = []
  apply List.filterMap_eq_nil_iff.mpr
  intro e member
  have ePC : e.pc ∈ ([0,3,6,11,15,19,23,26,30,32].map (address p.entry)) := by
    simp only [trace, List.mem_append] at member
    rcases member with (setup | copied) | tail
    · simp only [setupTrace, List.mem_cons, List.not_mem_nil, or_false] at setup
      rcases setup with eq | eq | eq | eq | eq | eq | eq | eq <;> subst e <;> simp [address]
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp copied
      simp [transfer]
    · simp only [suffix, List.mem_cons, List.not_mem_nil, or_false] at tail
      rcases tail with eq | eq <;> subst e <;> simp
  exact if_pos ePC

theorem equal (os : OS) : Equal (requirements (model os)) := by
  apply equalOf (record := record os) (footprint := footprint os) (interaction := interaction os)
  · intro load s t h run
    exact congrArg Regs.rax (observed h run).1.2.2
  · intro load s t h run
    exact ⟨(observed h run).1, (observed h run).2.1⟩
  · constructor
    · intro load s h
      obtain ⟨t, run, _⟩ := replay h
      exact ⟨t, run⟩
    · intro load s _
      let p := key load s.cpu
      change (trace p).length ≤ 10 + p.count
      simp [trace, setupTrace, transfers, suffix]
      omega

theorem linux_equal : LinuxExpected := equal .linux
theorem windows_equal : WindowsExpected := equal .windows
theorem macos_equal : MacosExpected := equal .macos

end Quic.CidPut.X86_64
