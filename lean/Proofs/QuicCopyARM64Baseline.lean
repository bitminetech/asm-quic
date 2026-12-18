import Expected.QuicCopyARM64Baseline
import Proofs.QuicCopyARM64
import Proofs.QuicCopyBaseline

set_option maxHeartbeats 1600000

namespace Quic.Copy.ARM64
open Arm64 Quic.Copy.Registered
open Quic.Put24.Contract (Load)

private theorem codeLength (os : OS) : imageSize os.profile = 56 := by cases os <;> rfl

private theorem codeValid (os : OS) (p : Public) (g : EntryGeometry os.profile p) :
    (region p.entry (imageSize os.profile)).Valid := by
  cases os <;> exact g.codeValid

private def Safe (os : OS) (p : Public) (e : Event) : Prop :=
  let r := registeredAccess e
  (region p.entry (imageSize os.profile)).Contains r.pc ∧
    AllowsRead os.profile p r.read ∧ AllowsWrite p r.write ∧ r.pc ∈ ordinary p.entry

private theorem safeSite (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (i : Nat) (bound : i < 14) {r w : Option (Address × Nat)}
    (read : AllowsRead os.profile p r) (write : AllowsWrite p w) :
    Safe os p (site p.entry i, r, w) :=
  ⟨containsAddress _ _ (codeValid os p g) (by change 4 * i < imageSize os.profile; rw [codeLength]; omega),
    read, write, List.mem_map.mpr ⟨i, List.mem_range.mpr bound, rfl⟩⟩

private theorem shifted (p : Address) (i j : Nat) : address (address p i) j = address p (i + j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem safeCore (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (i : Nat) (eight : Bool) (room : i + chunkWidth eight ≤ p.count) :
    ∀ e ∈ coreTrace p.entry (address p.dst i) (address p.src i) 0 (chunkWidth eight), Safe os p e := by
  have read : AllowsRead os.profile p (some (address p.src i, chunkWidth eight)) :=
    .inl (withinAddress _ _ _ g.srcValid room (by cases eight <;> simp [chunkWidth] at room <;> exact (by change i < p.count; omega)))
  have write : AllowsWrite p (some (address p.dst i, chunkWidth eight)) :=
    withinAddress _ _ _ g.dstValid room (by cases eight <;> simp [chunkWidth] at room <;> exact (by change i < p.count; omega))
  intro e member
  cases eight <;>
    simp [coreTrace, chunkWidth, List.range_succ, shifted] at member <;>
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact safeSite os p g _ (by decide) read (by trivial)
          | exact safeSite os p g _ (by decide) (by trivial) write
          | exact safeSite os p g _ (by decide) (by trivial) trivial

private theorem positiveWidth (eight : Bool) : 0 < chunkWidth eight := by cases eight <;> decide

private theorem safeLoop (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (i n : Nat) (eight : Bool) (room : i + n ≤ p.count) :
    ∀ e ∈ loopTrace p.entry (address p.dst i) (address p.src i) n eight, Safe os p e := by
  intro e member
  rw [loopTrace] at member
  split at member
  next h =>
    rcases List.mem_append.mp member with head | tail
    · exact safeCore os p g i eight (by omega) e head
    · simp only [shifted] at tail
      exact safeLoop os p g (i + chunkWidth eight) (n - chunkWidth eight) eight (by omega) e tail
  next h =>
    cases eight
    · simp at member
      rcases member with rfl | rfl | rfl <;> exact safeSite os p g _ (by decide) (by trivial) trivial
    · simp only [if_true, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with (rfl | rfl) | tail
      · exact safeSite os p g _ (by decide) (by trivial) trivial
      · exact safeSite os p g _ (by decide) (by trivial) trivial
      · exact safeLoop os p g i n false room e tail
termination_by 2 * n + if eight then 1 else 0
decreasing_by
  all_goals simp_wf
  all_goals first | (rw [if_pos (by assumption)] <;> decide) | (have positive := positiveWidth eight; omega)

private theorem traceFacts (os : OS) (p : Public) (g : EntryGeometry os.profile p) :
    ∀ e ∈ traceAt p,
      (region p.entry (imageSize os.profile)).Contains e.pc ∧
      AllowsRead os.profile p e.read ∧ AllowsWrite p e.write ∧ e.pc ∈ ordinary p.entry := by
  intro e member
  obtain ⟨actual, inside, same⟩ := List.mem_map.mp member
  subst e
  change actual ∈ (p.entry, some (p.countPointer, 8), none) :: _ at inside
  rcases List.mem_cons.mp inside with same | tail
  · subst actual
    simpa [site, address] using
        safeSite os p g 0 (by decide) (r := some (p.countPointer, 8)) (w := none) (.inr (.inl (permitsBase _ _))) (by trivial)
  · exact safeLoop os p g 0 p.count true (by omega) actual (by simpa [address] using tail)

private theorem deterministic {base : Address} {s t u : State} {events other : List Event}
    (first : Executes base events s t) (second : Executes base other s u)
    (length : events.length = other.length) : t = u := by
  induction first generalizing other u with
  | stop => cases second <;> simp_all
  | next _ fetched _ ih =>
    cases second with
    | stop => simp at length
    | next _ fetched' following =>
      have same := Option.some.inj (fetched.symm.trans fetched')
      cases same
      exact ih following (by simpa using length)

private theorem provenRun (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s) :
    ∃ out, (registered os).run l s (traceAt (key (os := os) l s)) out ∧
      getDst out = 0 ∧ Copied s.mem.read8 out.mem.read8 (getDst s) (getSrc s) (s.mem.read64 (getCount s)).toNat ∧
      (registered os).abi l s out ∧ Frame s out ∧
      (traceAt (key (os := os) l s)).length ≤ 5 * (s.mem.read64 (getCount s)).toNat + 6 := by
  have apart : ∀ i, i < (s.mem.read64 (getCount s)).toNat → ∀ j, j < words.length * 4 →
      address (getDst s) i ≠ address l.actualEntry j := by
    intro i hi j hj eq
    have dst := containsAddress _ i h.geometry.dstValid hi
    have code := containsAddress _ j (codeValid os _ h.geometry) (by
      change j < imageSize os.profile
      rw [codeLength]
      exact hj)
    change (region _ _).Contains (address (getDst s) i) at dst
    rw [eq] at dst
    apply h.geometry.separatedImage _ dst
    cases os <;> exact code
  obtain ⟨out, steps, length, live, ret, status, copied, frame⟩ :=
    framedCall l.actualEntry s h.pc h.live h.image h.countReadable h.permissions apart
      h.geometry.dstValid h.geometry.srcValid h.geometry.separatedSource
  exact ⟨out, ⟨rfl, steps⟩, status, copied, ⟨ret.trans h.link, live⟩, frame,
    by simpa only [traceAt, List.length_map] using length⟩

private theorem allRuns (os : OS) (l : Load os.profile) (s t : State) (ready : Loaded os l s)
    (run : (registered os).run l s (traceAt (key (os := os) l s)) t) :
    getDst t = 0 ∧ Copied s.mem.read8 t.mem.read8 (getDst s) (getSrc s) (s.mem.read64 (getCount s)).toNat ∧
      (registered os).abi l s t ∧ Frame s t := by
  obtain ⟨out, ran, status, copied, abi, frame, _⟩ := provenRun os l s ready
  cases deterministic ran.2 run.2 rfl
  exact ⟨status, copied, abi, frame⟩

private theorem baseline (os : OS) : Quic.Baseline.Equal (requirements (registered os)) := by
  apply completed
  · intro l s t ready run
    exact (allRuns os l s t ready run).1
  · intro l s t ready run
    exact (allRuns os l s t ready run).2.1
  · intro l s t ready run
    exact (allRuns os l s t ready run).2.2
  · refine ⟨?_, ?_⟩
    · intro l s ready
      obtain ⟨out, exec, _⟩ := provenRun os l s ready
      exact ⟨out, exec⟩
    · intro l s ready
      exact (provenRun os l s ready).elim fun _ h => h.2.2.2.2.2
  · intro l s ready e member
    obtain ⟨pc, read, write, _⟩ := traceFacts os (key (os := os) l s) ready.geometry e member
    exact ⟨pc, read, write⟩
  · intro l s ready
    exact ordinaryActions _ _ fun e member => (traceFacts os (key (os := os) l s) ready.geometry e member).2.2.2

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

theorem access_preserved {os : OS} {l : Load os.profile} {s t : State} {es}
    (h : Loaded os l s) (run : (registered os).run l s es t) :
    (∀ v, t.mem.perm v = s.mem.perm v) ∧
    (∀ v w, s.mem.canRead v w = true → t.mem.canRead v w = true) := by
  have apart : ∀ i, i < (s.mem.read64 (getCount s)).toNat → ∀ j, j < words.length * 4 →
      address (getDst s) i ≠ address l.actualEntry j := by
    intro i hi j hj eq
    have dst := containsAddress _ i h.geometry.dstValid hi
    have code := containsAddress _ j (codeValid os _ h.geometry) (by
      change j < imageSize os.profile
      rw [codeLength]
      exact hj)
    change (region _ _).Contains (address (getDst s) i) at dst
    rw [eq] at dst
    apply h.geometry.separatedImage _ dst
    cases os <;> exact code
  obtain ⟨out,exec,keep⟩ := accessCall l.actualEntry s h.pc h.live h.image
    h.countReadable h.permissions apart
  rw [deterministic run.2 exec rfl]
  exact keep

end Quic.Copy.ARM64
