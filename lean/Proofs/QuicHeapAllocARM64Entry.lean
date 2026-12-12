import Proofs.QuicHeapAllocARM64Order
import Proofs.QuicHeapAllocARM64Memory

namespace Quic.HeapAlloc.ARM64

open Arm64 Registered Quic.Baseline
open Quic.Put24.Contract (Load Profile)

def entryTrace (p : Buffers) : List Event :=
  [⟨pcAt p.entry 0, 4, some (.read, p.state + 952, 8)⟩,
   ⟨pcAt p.entry 1, 4, some (.read, p.requested, 8)⟩,
   plain p.entry 2, plain p.entry 3, plain p.entry 4]

structure ReadRequest (p : Buffers) (m : Memory) (s : State) : Prop where
  request : reg s 1 = m.read64 p.requested
  heapSize : reg s 8 = m.read64 (p.state + 952)
  passed : reg s 9 = reg s 8 - 16
  memory : s.mem = m
  regs : s.sp = p.stack ∧ reg s 0 = p.state ∧ reg s 2 = p.payload ∧
    reg s 30 = p.continuation

def entryState (a : Invocation) (p : Buffers) : State :=
  let s := a.initial
  let size := s.mem.read64 (p.state + 952)
  let requested := s.mem.read64 p.requested
  let c := (((putReg s 8 size).writeReg64 (.gpr 1) requested).writeReg64 (.gpr 9) (size - 16))
  (c.setPState (compareFlags requested (size - 16))).setPC
    (if (size - 16).toNat < requested.toNat then pcAt p.entry 54 else pcAt p.entry 5)

set_option maxHeartbeats 1000000 in
theorem prefix_steps {profile : Profile} {load : Load profile} {a : Invocation}
    (e : LoadedEntry load a) :
    let p := buffers load.actualEntry a
    Steps p.entry (entryTrace p) a.initial (entryState a p) := by
  let p := buffers load.actualEntry a
  let s := a.initial
  let size := s.mem.read64 (p.state + 952)
  let requested := s.mem.read64 p.requested
  let t0 := s
  let t1 := putReg t0 8 size |>.advancePC
  let t2 := putReg t1 1 requested |>.advancePC
  let t3 := putReg t2 9 (size - 16) |>.advancePC
  let t4 := t3.setPState (compareFlags requested (size - 16)) |>.advancePC
  obtain ⟨heap⟩ := e.heap
  have off : 952 + 8 ≤ p.extent := by
    have bounds : fixedBytes ≤ heap.start ∧ heap.start + blockBytes heap.top ≤ p.extent := heap.containsHeap
    unfold fixedBytes at bounds
    omega
  have insideSize := stateFits e.leases off (by decide : 0 < 8)
  have canSize : s.mem.canRead (reg t0 0 + 952) 8 = true :=
    e.readable _ _ (Or.inl insideSize)
  have canRequest : t1.mem.canRead (reg t1 1) 8 = true := by
    have eq : reg t1 1 = p.requested := putReg_other t0 8 1 size (by decide)
    rw [eq]
    exact e.readable _ _ (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩)
  have h18 : reg t1 8 = size := putReg_same _ _ _ (by decide)
  have h28 : reg t2 8 = size := (putReg_other t1 1 8 requested (by decide)).trans h18
  have h39 : reg t3 9 = size - 16 := putReg_same _ _ _ (by decide)
  have h21 : reg t2 1 = requested := putReg_same _ _ _ (by decide)
  have h31 : reg t3 1 = requested := (putReg_other t2 9 1 (size-16) (by decide)).trans h21
  have pc0 : t0.pc = pcAt p.entry 0 := by simpa [pcAt, p] using e.pc
  have pc1 : t1.pc = pcAt p.entry 1 := by
    change t0.pc + 4#64 = _
    rw [pc0]
    exact pc_plus p.entry 0 1
  have pc2 : t2.pc = pcAt p.entry 2 := by
    change t1.pc + 4#64 = _
    rw [pc1]
    exact pc_plus p.entry 1 1
  have pc3 : t3.pc = pcAt p.entry 3 := by
    change t2.pc + 4#64 = _
    rw [pc2]
    exact pc_plus p.entry 2 1
  have pc4 : t4.pc = pcAt p.entry 4 := by
    change t3.pc + 4#64 = _
    rw [pc3]
    exact pc_plus p.entry 3 1
  have step0 : run p.entry 0 t0 = t1 := effect0 _ _ canSize
  have step1 : run p.entry 1 t1 = t2 := by
    rw [effect1 _ _ canRequest, show reg t1 1 = p.requested from putReg_other t0 8 1 size (by decide)]
    rfl
  have step2 : run p.entry 2 t2 = t3 := by rw [effect2, h28]
  have step3 : run p.entry 3 t3 = t4 := by rw [effect3, h31, h39]
  have step4 : run p.entry 4 t4 = entryState a p := by
    rw [effect4, branchHI _ requested (size-16) _ rfl, pc4,
      show pcAt p.entry 4 + (200 : Word) = pcAt p.entry 54 from pc_plus p.entry 4 50]
    change (if (size-16).toNat < requested.toNat then t4.setPC (pcAt p.entry 54)
      else t4.advancePC) = t4.setPC (if (size-16).toNat < requested.toNat
        then pcAt p.entry 54 else pcAt p.entry 5)
    by_cases reject : (size-16).toNat < requested.toNat
    · simp only [if_pos reject]
    · simp only [if_neg reject]
      unfold State.advancePC
      rw [pc4]
      exact congrArg (t4.setPC) (pc_plus p.entry 4 1)
  have a0 := one (s := t0) ⟨0, by decide⟩ e.image e.live pc0 step0
  have a1 := one (s := t1) ⟨1, by decide⟩ e.image e.live pc1 step1
  have a2 := one (s := t2) ⟨2, by decide⟩ e.image e.live pc2 step2
  have a3 := one (s := t3) ⟨3, by decide⟩ e.image e.live pc3 step3
  have a4 := one (s := t4) ⟨4, by decide⟩ e.image e.live pc4 step4
  have obs : observe p.entry 1 t1 = ⟨pcAt p.entry 1, 4, some (.read, p.requested, 8)⟩ := by
    unfold observe pcAt
    rw [show reg t1 1 = p.requested from putReg_other t0 8 1 size (by decide)]
  have run := steps_append a0 (steps_append a1 (steps_append a2 (steps_append a3 a4)))
  change Steps p.entry (observe p.entry 0 t0 :: observe p.entry 1 t1 ::
    plain p.entry 2 :: plain p.entry 3 :: plain p.entry 4 :: []) t0 (entryState a p) at run
  rw [obs] at run
  exact run

theorem input_words {profile : Profile} {load : Load profile} {a : Invocation}
    (e : LoadedEntry load a) :
    let p := buffers load.actualEntry a
    ∀ h : Heap (stateBytes (bytes a.initial.mem) p) p.extent,
      (a.initial.mem.read64 (p.state + 952)).toNat = blockBytes h.top ∧
        (a.initial.mem.read64 p.requested).toNat = requestWord (bytes a.initial.mem) p := by
  dsimp only
  intro h
  let p := buffers load.actualEntry a
  have fit : fixedBytes ≤ h.start ∧ h.start + blockBytes h.top ≤ p.extent := h.containsHeap
  unfold fixedBytes at fit
  have s := state_word a.initial.mem p (e.leases.valid p.stateRegion (by simp [p]))
    (offset := 952) (by omega)
  have r := le64 a.initial.mem p.requested (e.leases.valid p.requestRegion (by simp [p]))
  refine ⟨s.symm.trans ?_, r.symm⟩
  exact h.size

end Quic.HeapAlloc.ARM64
