import Proofs.QuicStreamAdvanceARM64Finish

namespace Quic.StreamAdvance.ARM64

open Arm64 Quic.Baseline Quic.StreamAdvance.Registered
open Quic.HeapFree.Registered (Event)

def returnTrace (p : Buffers) : List Event :=
  [⟨pcAt p 200, 4, []⟩, ⟨pcAt p 204, 4, [(.read, frame p, 16)]⟩, ⟨pcAt p 208, 4, []⟩]

def returnZero (s : State) : State := scalar (scalar (scalar s 50) 51) 52

structure Restored {os : OS} (a : Invocation os) (s : State) : Prop where
  sp : s.sp = frame (buffers a)
  live : s.status = .Running
  vregs : s.vregs = a.initial.vregs
  regs : ∀ j : BitVec 5, 18 ≤ j.toNat → j ≠ 29#5 → j ≠ 30#5 →
    s.regs.read j = a.initial.regs.read j
  image : HasImage (buffers a).entry s.mem
  readable : ∀ off : Nat, off + 8 ≤ 48 →
    s.mem.canRead (frame (buffers a) + BitVec.ofNat 64 off) 8 = true
  fp : s.mem.read64 (frame (buffers a)) = reg a.initial 29
  lr : s.mem.read64 (frame (buffers a) + 8) = reg a.initial 30

set_option maxHeartbeats 1000000 in
theorem return_zero {os : OS} {load : Quic.Put24.Contract.Load os.profile} {a : Invocation os}
    {s : State} (entry : Loaded load a) (ctl : Restored a s) (pc : s.pc = pcAt (buffers a) 200) :
    let p := buffers a
    let t := returnZero s
    Steps p.entry p.heapEntry (returnTrace p) s t ∧ t.pc = p.ret ∧ t.mem = s.mem ∧
    reg t 0 = 0 ∧ t.sp = a.initial.sp ∧ t.status = .Running ∧ t.vregs = a.initial.vregs ∧
    ∀ j : BitVec 5, 18 ≤ j.toNat → t.regs.read j = a.initial.regs.read j := by
  let p := buffers a
  let s16 := scalar s 50
  let s17 := scalar s16 51
  let s18 := scalar s17 52
  have img := ctl.image
  have pc16 : s16.pc = pcAt p 204 := by
    change s.pc + 4 = _
    rw [pc]
    change p.entry + 200 + 4 = p.entry + 204
    bv_omega
  have pc17 : s17.pc = pcAt p 208 := by
    change s16.pc + 4 = _
    rw [pc16]
    change p.entry + 204 + 4 = p.entry + 208
    bv_omega
  have grant : Grant s16 51 := by
    change s.spAligned = true ∧ s.mem.canRead s.sp 8 = true ∧ s.mem.canRead (s.sp + 8) 8 = true
    rw [ctl.sp]
    have align := spAligned_of_mod s (ctl.sp.symm ▸ frame_mod entry.geometry entry.stackAligned)
    have zeroRead := ctl.readable 0 (by decide)
    have at0 : frame p + BitVec.ofNat 64 0 = frame p := by exact BitVec.add_zero _
    change s.mem.canRead (frame p + BitVec.ofNat 64 0) 8 = true at zeroRead
    rw [at0] at zeroRead
    exact ⟨align, zeroRead, ctl.readable 8 (by decide)⟩
  have live16 : s16.status = .Running := ctl.live
  have live17 : s17.status = .Running := ctl.live
  have reached : Steps p.entry p.heapEntry (returnTrace p) s s18 := by
    have exec := scalarStep (callee := p.heapEntry) (s := s) ⟨50, by decide⟩ img ctl.live pc trivial
      (scalarStep (s := s16) ⟨51, by decide⟩ img live16 pc16 grant
        (scalarStep (s := s17) ⟨52, by decide⟩ img live17 pc17 trivial (.stop s18)))
    have o17 : observe p.entry 51 s16 = ⟨pcAt p 204, 4, [(.read, frame p, 16)]⟩ := by
      change Event.mk (pcAt p 204) 4 [(.read, s.sp, 16)] = _
      rw [ctl.sp]
    change Steps p.entry p.heapEntry (observe p.entry 50 s :: observe p.entry 51 s16 ::
      observe p.entry 52 s17 :: []) s s18 at exec
    rw [o17] at exec
    exact exec
  refine ⟨reached, ?_, rfl, rfl, ?_, ctl.live, ctl.vregs, ?_⟩
  · change s.mem.read64 (s.sp + 8) = reg a.initial 30
    rw [ctl.sp]
    exact ctl.lr
  · change s.sp + 48 = a.initial.sp
    rw [ctl.sp]
    change a.initial.sp - 48 + 48 = a.initial.sp
    bv_omega
  · intro j hi
    have no0 : j ≠ 0#5 := by intro eq; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hi
    change (((s.regs.write 0 0).write 29 (s.mem.read64 s.sp)).write 30
      (s.mem.read64 (s.sp + 8))).read j = _
    have savedFP : s.mem.read64 s.sp = reg a.initial 29 := by rw [ctl.sp]; exact ctl.fp
    have savedLR : s.mem.read64 (s.sp + 8) = reg a.initial 30 := by rw [ctl.sp]; exact ctl.lr
    rw [savedFP, savedLR]
    by_cases n30 : j = 30#5
    · subst j
      rfl
    · by_cases n29 : j = 29#5
      · subst j
        rfl
      · have same := ctl.regs j hi n29 n30
        simp [RegFile.read, RegFile.write, RegFile.read, no0, n29, n30] at same ⊢
        exact same

end Quic.StreamAdvance.ARM64
