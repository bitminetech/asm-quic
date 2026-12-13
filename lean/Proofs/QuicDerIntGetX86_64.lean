import Proofs.QuicDerIntGetX86_64Witness

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

namespace Quic.DerIntGet.X86_64
open X86
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load)

theorem magnitudeBytes {os : OS} {l : Load os.profile} {g : Guest}
    (h : Loaded os l g) (p := key (os := os) l g.cpu)
    (same : p = key (os := os) l g.cpu := by rfl)
    (sign : Bool) (accept : path p = .accepted sign) :
    slice (writtenMem p g.cpu.mem 32).read p.magnitude 32 = plannedMagnitude p := by
  subst p
  let p := key (os := os) l g.cpu
  change path p = .accepted sign at accept
  change slice (writtenMem p g.cpu.mem 32).read p.magnitude 32 = plannedMagnitude p
  obtain ⟨_, mag, _, _, total, copyEnd, endBound⟩ := path_accept p sign accept
  have fit := Nat.le_trans mag h.geometry.declaredMagnitude
  have inputLen : p.bytes.length = p.count := h.geometry.captured
  have copyFit : p.copyCount ≤ p.bytes.length - p.copyOffset := by omega
  have rightLen : (plannedMagnitude p).length = 32 := by
    simpa [plannedMagnitude, Nat.min_eq_left copyFit] using total
  apply List.ext_getElem ((slice_length _ _ _).trans rightLen.symm)
  intro i il ir
  have hi : i < 32 := by simpa [slice_length] using il
  rw [slice_get _ _ _ _ hi, updateCell h 32 fit i hi]
  change UInt8.ofBitVec (valueAt p g.cpu.mem i) = _
  unfold plannedMagnitude
  by_cases short : i < p.zeroCount
  · rw [List.getElem_append_left (by simpa using short)]
    simp [valueAt, short]
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt short)]
    have raw : p.copyOffset + (i-p.zeroCount) < p.count := by omega
    simp only [List.length_replicate, List.getElem_take, List.getElem_drop, valueAt, if_neg short]
    exact (slice_get g.cpu.mem.read p.input p.count _ raw).symm

theorem output (os : OS) : Output (registered os) := by
  intro l g es t h run
  let p := key (os := os) l g.cpu
  have model := (allRuns h run).2
  have plan : result p = plannedResult p := result_plan p h.geometry.captured
  have final : t.cpu.mem = finalMem p g.cpu.mem := model.mem
  have permission : (registered os).permissions g t := by
    have same := run.2.2.2
    change t.extents = g.extents ∧ t.readable = g.readable ∧
      t.writable = g.writable ∧ t.executable = g.executable
    rw [same]
    exact ⟨rfl, rfl, rfl, rfl⟩
  change (match (result p).2 with
    | none => True
    | some v => t.cpu.mem.readSize .q p.next = BitVec.ofNat 64 v.next ∧
      match v.magnitude with
      | none => True
      | some bytes => slice t.cpu.mem.read p.magnitude 32 = bytes ∧
          CanonicalPrefix ((p.bytes.take p.count).drop p.start) bytes (v.next-p.start)) ∧
    (∀ a, ¬ Published p a → t.cpu.mem.read a = g.cpu.mem.read a) ∧
    (registered os).permissions g t
  cases eq : path p with
  | accepted sign =>
    obtain ⟨next, mag, _, _, _, _, _⟩ := path_accept p sign eq
    have nf := Nat.le_trans next h.geometry.declaredNext
    have mf := Nat.le_trans mag h.geometry.declaredMagnitude
    have mem : t.cpu.mem = writtenMem p g.cpu.mem 32 := by simpa [finalMem, eq] using final
    have frame := writeFrame h nf 32 mf
    have outcome : (result p).2 = some ⟨p.endOffset, some (plannedMagnitude p)⟩ := by
      rw [plan]
      simp [plannedResult, eq]
    rw [outcome]
    refine ⟨⟨?_, ?_, canonicalResult p _ _ outcome rfl⟩, ?_, permission⟩
    · rw [mem]
      exact publishedWord h nf 32 mf
    · rw [mem]
      exact magnitudeBytes h p rfl sign eq
    · intro a outside
      rw [mem]
      apply frame
      simpa [Published, outcome, writtenRange, nextRange, magnitudeRange] using outside
  | needNext | needMagnitude =>
    have mem : t.cpu.mem = g.cpu.mem := by simpa [finalMem, eq] using final
    have outcome : (result p).2 = none := by rw [plan]; simp [plannedResult, eq]
    simp only [outcome, true_and]
    exact ⟨fun _ _ => mem ▸ rfl, permission⟩
  | _ =>
    have cap := path_next p (by simp [eq, Path.writesNext])
    have nf := Nat.le_trans cap h.geometry.declaredNext
    have mem : t.cpu.mem = nextMem p g.cpu.mem 0 := by simpa [finalMem, eq] using final
    have frame := nextMemFrame h nf 0
    have outcome : (result p).2 = some ⟨0, none⟩ := by
      rw [plan]
      simp [plannedResult, eq]
    rw [outcome]
    refine ⟨⟨?_, trivial⟩, ?_, permission⟩
    · change t.cpu.mem.readSize .q p.next = BitVec.ofNat 64 0
      rw [mem]
      exact readWordWrite _ _ _
    · intro a out
      change ¬ Published p a at out
      change t.cpu.mem.read a = g.cpu.mem.read a
      rw [mem]
      apply frame
      change (result p).2 = some ⟨0, none⟩ at outcome
      simpa [Published, outcome, nextRange] using out

theorem baseline (os : OS) : Quic.Baseline.Equal (requirements (registered os)) := by
  apply completed (registered os)
  · intro l g es t h run
    have w := (allRuns h run).2.status
    change t.cpu.regs.rax.toNat = (result (key (os := os) l g.cpu)).1
    rw [result_plan _ h.geometry.captured]
    exact w
  · exact output os
  · intro l g es t h run e he
    let p := key (os := os) l g.cpu
    have geometry : Geometry os.profile 215 p g.extents := h.geometry
    have stackWidth : os.profile.stack = 8 := by cases os <;> rfl
    rw [(allRuns h run).1] at he
    obtain ⟨⟨i, hi, eq⟩, rd, wr⟩ := traceSafe geometry stackWidth e he
    refine ⟨?_, rd, wr⟩
    change (region p.entry 215).Contains e.pc
    rw [eq]
    exact contains_of_index p.entry geometry.codeValid (offsetWithin i hi)
  · intro l g es t h run
    have w := (allRuns h run).2
    exact ⟨run.2.1, w.live, w.stack, w.frame⟩
  · refine ⟨?_, ?_⟩
    · intro l g h
      obtain ⟨t, w⟩ := witness h
      exact ⟨_, t, w.run⟩
    · intro l g es t h run
      rw [(allRuns h run).1]
      exact traceBound _
  · intro l g es t l' g' es' t' h h' eq run run'
    rw [(allRuns h run).1, (allRuns h' run').1]
    exact congrArg traceX86 eq
  · intro l g es t h run
    let p := key (os := os) l g.cpu
    have geometry : Geometry os.profile 215 p g.extents := h.geometry
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    have stackWidth : os.profile.stack = 8 := by cases os <;> rfl
    rw [(allRuns h run).1] at he
    obtain ⟨⟨i, hi, eq⟩, _, _⟩ := traceSafe geometry stackWidth e he
    have siteMem : e.pc ∈ ordinary p.entry := by
      unfold ordinary
      have length : i < offsets.length := hi
      have member : offsets[i]! ∈ offsets := by
        rw [getElem!_pos offsets i length]
        exact List.getElem_mem length
      exact List.mem_map.mpr ⟨offsets[i]!, member, eq.symm⟩
    change (if e.pc ∈ ordinary p.entry then none else some _) = none
    simp [siteMem]

theorem linux_equal : LinuxExpected := baseline .linux
theorem macos_equal : MacosExpected := baseline .macos
theorem windows_equal : WindowsExpected := baseline .windows

end Quic.DerIntGet.X86_64
