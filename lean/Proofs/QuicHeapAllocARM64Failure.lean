import Proofs.QuicHeapAllocARM64Exhausted
import Proofs.QuicHeapAllocOutput

namespace Quic.HeapAlloc.ARM64
open Arm64 Registered Quic.Baseline
open Quic.Put24.Contract (Load Profile)

theorem return_outside {profile : Profile} {load : Load profile} {a : Invocation}
    (e : LoadedEntry load a) :
    ∀ i : Fin words.length, returnPC load ≠ load.actualEntry + BitVec.ofNat 64 (4*i.val) := by
  intro i eq
  obtain ⟨_, _, _, _, ret, _, _, _, _⟩ := e.linked
  have loc := codeFits e.leases i
  have code : (Region.mk load.actualEntry image.length).Contains (returnPC load) := by
    rw [eq]
    have h := loc.2
    change load.actualEntry.toNat ≤ (load.actualEntry + BitVec.ofNat 64 (4*i.val)).toNat ∧
      (load.actualEntry + BitVec.ofNat 64 (4*i.val)).toNat < load.actualEntry.toNat + image.length
    exact ⟨loc.1, by change (load.actualEntry + BitVec.ofNat 64 (4*i.val)).toNat + 4 ≤ load.actualEntry.toNat + image.length at h; omega⟩
  apply e.leases.returnOutside
  rwa [ret]

set_option maxHeartbeats 1000000 in
theorem failure_execution {profile : Profile} {load : Load profile} {a : Invocation}
    (e : LoadedEntry load a) :
    let p := buffers load.actualEntry a
    (expected (bytes a.initial.mem) p).payload = 0 →
    ∃ events t, Steps p.entry events a.initial t ∧ t.pc = returnPC load ∧ reg t 0 = 0 ∧
      bytes t.mem = outputBytes (bytes a.initial.mem) p ∧
      (∀ event ∈ events, permitted p image.length 0 event) ∧ events.length ≤ 1400 ∧
      t.status = a.initial.status ∧ t.sp = a.initial.sp ∧ t.vregs = a.initial.vregs ∧
      ∀ r : BitVec 5, 18 ≤ r.toNat → t.regs.read r = a.initial.regs.read r := by
  dsimp only
  intro zero
  let p := buffers load.actualEntry a
  let mem := stateBytes (bytes a.initial.mem) p
  let n := requestWord (bytes a.initial.mem) p
  obtain ⟨h⟩ := e.heap
  by_cases fits : n + 16 ≤ blockBytes h.top
  · have absent : select mem (blockBytes h.top) n = none := by
      have answer : (result mem n).payload = 0 := zero
      have size : readLE mem heapSizeField 8 = blockBytes h.top := h.size
      cases pick : select mem (blockBytes h.top) n with
      | none => rfl
      | some choice =>
        obtain ⟨w, k, o⟩ := choice
        unfold result at answer
        rw [size, pick] at answer
        change readLE mem heapOffsetField 8 + o + headerBytes = 0 at answer
        unfold headerBytes at answer
        omega
    obtain ⟨want, _, t, rest⟩ := exhausted_reference e h fits absent
    exact ⟨exhaustedTrace p want h.top, t, rest⟩
  · obtain ⟨t, run, pc, status, memEq, all, live, sp, vr, gr⟩ := oversize_reference e h (Nat.lt_of_not_ge fits)
    exact ⟨entryTrace p ++ emptyTail p, t, run, pc, status, memEq, all, by simp [entryTrace, emptyTail], live, sp, vr, gr⟩

theorem failure_run {os : OS} {load : Load os.profile} {a : Invocation}
    {t : State} {events : List Event}
    (e : LoadedEntry load a) (run : (registered os).run load a events t)
    (zero : (expected ((registered os).before a) ((registered os).buffers load a)).payload = 0) :
    let p := buffers load.actualEntry a
    (registered os).returned load a t ∧ reg t 0 = 0 ∧
      bytes t.mem = outputBytes (bytes a.initial.mem) p ∧
      (∀ event ∈ events, permitted p image.length 0 event) ∧ events.length ≤ 1400 ∧
      ∀ address, p.state.toNat ≤ address → address < p.state.toNat + p.extent →
        bytes t.mem address = bytes a.initial.mem address := by
  dsimp only
  obtain ⟨actual, out, actualSteps, ret, status, memEq, safe, bound, live, stack, vr, gr⟩ :=
    failure_execution e zero
  obtain ⟨rfl, rfl⟩ := first_return_unique actualSteps run.1 (ret.trans run.2.symm)
    (fun i ne => return_outside e i (ret.symm.trans ne))
  obtain ⟨h⟩ := e.heap
  refine ⟨⟨ret, stack, live.trans e.live, gr, vr⟩, status, memEq, safe, bound, ?_⟩
  intro address lo hi
  rw [memEq]
  exact no_room_bytes e.leases h zero lo hi

end Quic.HeapAlloc.ARM64
