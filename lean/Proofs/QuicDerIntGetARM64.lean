import Proofs.QuicDerIntGetARM64Witness

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

namespace Quic.DerIntGet.ARM64
open Arm64
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load)

theorem magnitudeBytes {os : OS} {l : Load os.profile} {g : Guest}
    (h : Loaded os l g) (p := key (os := os) l g.state)
    (same : p = key (os := os) l g.state := by rfl)
    (sign : Bool) (accept : path p = .accepted sign) :
    slice (writtenMem p g.state.mem 32).read8 p.magnitude 32 = plannedMagnitude p := by
  subst p
  let p := key (os := os) l g.state
  change path p = .accepted sign at accept
  change slice (writtenMem p g.state.mem 32).read8 p.magnitude 32 = plannedMagnitude p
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
  change UInt8.ofBitVec (valueAt p g.state.mem i) = _
  unfold plannedMagnitude
  by_cases short : i < p.zeroCount
  · rw [List.getElem_append_left (by simpa using short)]
    simp [valueAt, short]
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt short)]
    have raw : p.copyOffset + (i-p.zeroCount) < p.count := by omega
    simp only [List.length_replicate, List.getElem_take, List.getElem_drop, valueAt, if_neg short]
    exact (slice_get g.state.mem.read8 p.input p.count _ raw).symm

theorem output (os : OS) : Output (registered os) := by
  intro l g es t h run
  let p := key (os := os) l g.state
  have model := (allRuns h run).2
  have plan : result p = plannedResult p := result_plan p h.geometry.captured
  have final : t.state.mem = finalMem p g.state.mem := model.mem
  have permission (m : Memory) (fr : ∀ a, m.perm a = g.state.mem.perm a)
      (eq : t.state.mem = m) : (registered os).permissions g t :=
    ⟨run.2.2.2, fun a => eq ▸ fr a⟩
  change (match (result p).2 with
    | none => True
    | some v => t.state.mem.read64 p.next = BitVec.ofNat 64 v.next ∧
      match v.magnitude with
      | none => True
      | some bytes => slice t.state.mem.read8 p.magnitude 32 = bytes ∧
          CanonicalPrefix ((p.bytes.take p.count).drop p.start) bytes (v.next-p.start)) ∧
    (∀ a, ¬ Published p a → t.state.mem.read8 a = g.state.mem.read8 a) ∧
    (registered os).permissions g t
  cases eq : path p with
  | accepted sign =>
    obtain ⟨next, mag, _, _, _, _, _⟩ := path_accept p sign eq
    have nf := Nat.le_trans next h.geometry.declaredNext
    have mf := Nat.le_trans mag h.geometry.declaredMagnitude
    have mem : t.state.mem = writtenMem p g.state.mem 32 := by simpa [finalMem, eq] using final
    have frame := writeFrame h nf 32 mf
    have outcome : (result p).2 = some ⟨p.endOffset, some (plannedMagnitude p)⟩ := by
      rw [plan]
      simp [plannedResult, eq]
    rw [outcome]
    refine ⟨⟨?_, ?_, canonicalResult p _ _ outcome rfl⟩, ?_, permission _ frame.1 mem⟩
    · rw [mem]
      exact publishedWord h nf 32 mf
    · rw [mem]
      exact magnitudeBytes h p rfl sign eq
    · intro a outside
      rw [mem]
      apply frame.read8
      simpa [Published, outcome, writtenRange, nextRange, magnitudeRange] using outside
  | needNext | needMagnitude =>
    have mem : t.state.mem = g.state.mem := by simpa [finalMem, eq] using final
    have outcome : (result p).2 = none := by rw [plan]; simp [plannedResult, eq]
    simp only [outcome, true_and]
    exact ⟨fun _ _ => mem ▸ rfl, permission _ (fun _ => rfl) mem⟩
  | _ =>
    have cap := path_next p (by simp [eq, Path.writesNext])
    have nf := Nat.le_trans cap h.geometry.declaredNext
    have mem : t.state.mem = nextMem p g.state.mem 0 := by simpa [finalMem, eq] using final
    have frame := nextMemFrame h nf 0
    have outcome : (result p).2 = some ⟨0, none⟩ := by
      rw [plan]
      simp [plannedResult, eq]
    rw [outcome]
    refine ⟨⟨?_, trivial⟩, ?_, permission _ frame.1 mem⟩
    · change t.state.mem.read64 p.next = BitVec.ofNat 64 0
      rw [mem]
      exact readWordWrite _ _ _
    · intro a out
      change ¬ Published p a at out
      change t.state.mem.read8 a = g.state.mem.read8 a
      rw [mem]
      apply frame.read8
      change (result p).2 = some ⟨0, none⟩ at outcome
      simpa [Published, outcome, nextRange] using out

theorem baseline (os : OS) : Quic.Baseline.Equal (requirements (registered os)) := by
  apply completed (registered os)
  · intro l g es t h run
    have w := (allRuns h run).2.status
    change (r64 t.state .x0).toNat = (result (key (os := os) l g.state)).1
    rw [result_plan _ h.geometry.captured]
    exact w
  · exact output os
  · intro l g es t h run e he
    let p := key (os := os) l g.state
    have geometry : Geometry os.profile 256 p g.extents := h.geometry
    rw [(allRuns h run).1] at he
    obtain ⟨⟨i, hi, eq⟩, rd, wr⟩ := traceSafe geometry e he
    refine ⟨?_, rd, wr⟩
    change (region p.entry 256).Contains e.pc
    rw [eq]
    exact contains_of_index p.entry geometry.codeValid (by omega : 4*i < 256)
  · intro l g es t h run
    have w := (allRuns h run).2
    exact ⟨run.2.1, w.live, w.frame⟩
  · refine ⟨?_, ?_⟩
    · intro l g h
      obtain ⟨t, w⟩ := witness h
      exact ⟨_, t, w.run⟩
    · intro l g es t h run
      rw [(allRuns h run).1]
      exact traceBound _
  · intro l g es t l' g' es' t' h h' eq run run'
    rw [(allRuns h run).1, (allRuns h' run').1]
    exact congrArg traceArm eq
  · intro l g es t h run
    let p := key (os := os) l g.state
    have geometry : Geometry os.profile 256 p g.extents := h.geometry
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    rw [(allRuns h run).1] at he
    obtain ⟨⟨i, hi, eq⟩, _, _⟩ := traceSafe geometry e he
    have siteMem : e.pc ∈ ordinary p.entry := by
      unfold ordinary
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, eq.symm⟩
    change (if e.pc ∈ ordinary p.entry then none else some _) = none
    simp [siteMem]

theorem linux_equal : LinuxExpected := baseline .linux
theorem macos_equal : MacosExpected := baseline .macos
theorem windows_equal : WindowsExpected := baseline .windows

end Quic.DerIntGet.ARM64
