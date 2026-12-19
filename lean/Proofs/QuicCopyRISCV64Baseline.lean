import Expected.QuicCopyRISCV64Baseline
import Proofs.QuicCopyRISCV64Loop
import Proofs.QuicCopyBaseline

noncomputable section
set_option maxHeartbeats 1600000
namespace Quic.Copy.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Copy.Registered
open Quic.Put24.Contract (Load)

private def Safe (p : Public) (e : Event) : Prop :=
  (region p.entry 50).Contains e.pc ∧ AllowsRead .linuxRV p e.read ∧
    AllowsWrite p e.write ∧ e.pc ∈ ordinary p.entry

private theorem safeSite (p : Public) (g : EntryGeometry .linuxRV p) (i : Nat)
    (inSites : i ∈ sites) {r w : Option (Address × Nat)}
    (read : AllowsRead .linuxRV p r) (write : AllowsWrite p w) :
    Safe p ⟨address p.entry i, r, w⟩ := by
  have valid : (region p.entry 50).Valid := by
    have h := g.codeValid
    change p.entry.toNat + 52 ≤ 2^64 at h
    change p.entry.toNat + 50 ≤ 2^64
    omega
  have small : i < 50 := by
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inSites
    rcases inSites with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      omega
  exact ⟨containsAddress _ _ valid small, read, write, List.mem_map.mpr ⟨i, inSites, rfl⟩⟩

private theorem safeIteration (p : Public) (g : EntryGeometry .linuxRV p) (i : Nat) (eight : Bool)
    (room : i + (if eight then 8 else 1) ≤ p.count) :
    ∀ e ∈ iterationEvents p.entry (address p.src i) (address p.dst i) eight, Safe p e := by
  let width := if eight then 8 else 1
  have pos : 0 < width := by cases eight <;> decide
  have inside : i < p.count := by change i + width ≤ p.count at room; omega
  have read : AllowsRead .linuxRV p (some (address p.src i, width)) :=
    .inl (withinAddress _ _ _ g.srcValid room inside)
  have write : AllowsWrite p (some (address p.dst i, width)) :=
    withinAddress _ _ _ g.dstValid room inside
  intro e member
  cases eight <;>
    simp only [iterationEvents, Bool.false_eq_true, if_false, if_true,
      List.mem_cons, List.not_mem_nil, or_false] at member <;>
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact safeSite p g _ (by decide) read (by trivial)
          | exact safeSite p g _ (by decide) (by trivial) write
          | exact safeSite p g _ (by decide) (by trivial) (by trivial)

private theorem advanceAddress (a : Address) (i j : Nat) :
    address a i + BitVec.ofNat 64 j = address a (i + j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem positiveWidth (eight : Bool) : 0 < (if eight then 8 else 1 : Nat) := by
  cases eight <;> decide

private theorem safeLoop (p : Public) (g : EntryGeometry .linuxRV p)
    (i n : Nat) (eight : Bool) (room : i + n ≤ p.count) :
    ∀ e ∈ loopEvents p.entry (address p.src i) (address p.dst i) n eight, Safe p e := by
  intro e member
  rw [loopEvents] at member
  by_cases fits : (if eight then 8 else 1) ≤ n
  · rw [if_pos fits] at member
    rcases List.mem_append.mp member with head | tail
    · exact safeIteration p g i eight (by omega) e head
    · simp only [advanceAddress] at tail
      exact safeLoop p g (i + (if eight then 8 else 1)) (n - (if eight then 8 else 1)) eight (by omega) e tail
  · rw [if_neg fits] at member
    by_cases phase : eight = true
    · rw [if_pos phase] at member
      rcases List.mem_cons.mp member with rfl | tail
      · exact safeSite p g _ (by decide) (by trivial) (by trivial)
      · exact safeLoop p g i n false room e tail
    · rw [if_neg phase] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> exact safeSite p g _ (by decide) (by trivial) (by trivial)
termination_by 2 * n + if eight then 1 else 0
decreasing_by
  all_goals simp_wf
  all_goals first | (rw [if_pos (by assumption)] <;> decide) | (have positive := positiveWidth eight; omega)

private theorem traceFacts (p : Public) (g : EntryGeometry .linuxRV p) :
    ∀ e ∈ traceAt p,
      (region p.entry 50).Contains e.pc ∧ AllowsRead .linuxRV p e.read ∧
        AllowsWrite p e.write ∧ e.pc ∈ ordinary p.entry := by
  intro e member
  obtain ⟨raw, inside, same⟩ := List.mem_map.mp member
  subst e
  rcases List.mem_append.mp inside with head | tail
  · unfold publicEntryEvents at head
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at head
    rcases head with (h | rfl | rfl | rfl) | last
    · subst raw
      simpa [Safe, address] using
        safeSite p g 0 (by decide) (r := some (p.countPointer, 8)) (w := none) (.inr (.inl (permitsBase _ _))) (by trivial)
    · exact safeSite p g 2 (by decide) (by trivial) (by trivial)
    · exact safeSite p g 6 (by decide) (by trivial) (by trivial)
    · exact safeSite p g 8 (by decide) (by trivial) (by trivial)
    · split at last
      · obtain rfl := List.mem_singleton.mp last
        exact safeSite p g 10 (by decide) (by trivial) (by trivial)
      · simp at last
  · exact safeLoop p g 0 p.count (widthGuard p) (by omega) raw (by simpa [address] using tail)

private theorem deterministic {s t u : RAMMachine} {events other : List Event}
    (first : ObservedReplay s events t) (second : ObservedReplay s other u)
    (length : events.length = other.length) : t = u := by
  induction first generalizing other u with
  | done => cases second <;> simp_all
  | step _ _ _ retired _ ih =>
    cases second with
    | done => simp at length
    | step _ _ _ retired' following =>
      have same := (EStateM.Result.ok.inj (retired.symm.trans retired')).2
      cases same
      exact ih following (by simpa using length)

private theorem traceLength (l : Load .linuxRV) (s : Input) :
    (traceAt (key l s)).length = (callEvents s.call s.map).length := by
  simp only [traceAt, List.length_map]
  rfl

private theorem copied (l : Load .linuxRV) (s : Input) (out : RAMMachine)
    (ready : Loaded l s) (snap : Snapshot s.call s.map s.physicalAt out) :
    Copied (view s.call.state s.physicalAt) (view out s.physicalAt)
      s.call.dst s.call.src (s.call.remaining s.map).toNat := by
  intro a
  split
  next yes =>
    let i := a.toNat - s.call.dst.toNat
    have index : address s.call.dst i = a := address_index _ _ yes.1
    have small : i < (s.call.remaining s.map).toNat := by unfold i; have lo := yes.1; have hi := yes.2; omega
    have value := snap.1 i small
    have source := ready.sourceView i small
    change out.mem[(s.physicalAt (address s.call.dst i)).toNat]? =
      some (s.map.byteAt (address s.call.src i)) at value
    rw [index] at value
    simp only [view, value, Option.getD_some]
    exact source.symm
  next no =>
    unfold view
    rw [snap.2 _ (ready.noAlias a no)]

private theorem provenRun (l : Load .linuxRV) (s : Input) (ready : Loaded l s) :
    ∃ out, registered.run l s (traceAt (key l s)) out ∧
      registered.status out = 0 ∧
      Copied (registered.before s) (registered.after out) s.call.dst s.call.src (s.call.remaining s.map).toNat ∧
      registered.abi l s out ∧ registered.frame l s out ∧
      (traceAt (key l s)).length ≤ registered.bound (key l s).count := by
  obtain ⟨out, exec, bound, target, zero, snap, regs⟩ :=
    callObserved s.call s.map s.physicalAt (continuation l) ready.ready ready.targetEven ready.loan ready.placement
  refine ⟨⟨out, s.physicalAt⟩, ⟨rfl, rfl, exec⟩, ?_, copied l s out ready snap, target, regs, ?_⟩
  · change (out.regs.get? .x10).getD 1 = 0
    simp [zero]
  · rwa [traceLength]

private theorem allRuns (l : Load .linuxRV) (s : Input) (t : Output) (ready : Loaded l s)
    (run : registered.run l s (traceAt (key l s)) t) :
    registered.status t = 0 ∧
    Copied (registered.before s) (registered.after t) s.call.dst s.call.src (s.call.remaining s.map).toNat ∧
    registered.abi l s t ∧ registered.frame l s t := by
  obtain ⟨⟨out, map⟩, ran, status, bytes, abi, frame, _⟩ := provenRun l s ready
  obtain ⟨t, placement⟩ := t
  obtain ⟨_, same, replay⟩ := run
  obtain ⟨_, known, exec⟩ := ran
  change placement = s.physicalAt at same
  change map = s.physicalAt at known
  subst placement
  subst map
  cases deterministic exec replay rfl
  exact ⟨status, bytes, abi, frame⟩

theorem linux_equal : LinuxExpected := by
  apply completed
  · intro l s t ready run
    exact (allRuns l s t ready run).1
  · intro l s t ready run
    exact (allRuns l s t ready run).2.1
  · intro l s t ready run
    exact (allRuns l s t ready run).2.2
  · refine ⟨?_, ?_⟩
    · intro l s ready
      obtain ⟨out, exec, _⟩ := provenRun l s ready
      exact ⟨out, exec⟩
    · intro l s ready
      exact (provenRun l s ready).elim fun _ h => h.2.2.2.2.2
  · intro l s ready e member
    obtain ⟨pc, read, write, _⟩ := traceFacts (key l s) ready.geometry e member
    exact ⟨pc, read, write⟩
  · intro l s ready
    exact ordinaryActions _ _ fun e member => (traceFacts (key l s) ready.geometry e member).2.2.2

/-- Interface for live callers that supply the registered copy entry. -/
theorem callerRun (l : Load .linuxRV) (s : Input) (ready : Loaded l s) :
    ∃ out, registered.run l s (traceAt (key l s)) out ∧
      registered.status out = 0 ∧
      Copied (registered.before s) (registered.after out) s.call.dst s.call.src (s.call.remaining s.map).toNat ∧
      registered.abi l s out ∧ registered.frame l s out ∧
      (traceAt (key l s)).length ≤ registered.bound (key l s).count :=
  provenRun l s ready

theorem callerTrace (p : Public) (g : EntryGeometry .linuxRV p) :
    ∀ e ∈ traceAt p,
      (region p.entry 50).Contains e.pc ∧ AllowsRead .linuxRV p e.read ∧
        AllowsWrite p e.write ∧ e.pc ∈ ordinary p.entry :=
  traceFacts p g

end Quic.Copy.RISCV64
