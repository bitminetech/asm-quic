import Proofs.QuicStreamDropRxARM64TestHead

namespace Quic.StreamDropRx.ARM64

open Arm64 Quic.Baseline Quic.StreamDropRx.Registered
open Quic.HeapAlloc (readLE)
open Quic.HeapFree.Registered (Event)

def updateRead (s : State) : State := scalar (scalar (scalar s 8) 9) 10

def updateReadTrace (p : Buffers) (off : Nat) : List Event :=
  [⟨pcAt p 32, 4, [(.read, frame p + 16, 8)]⟩, ⟨pcAt p 36, 4, []⟩,
    ⟨pcAt p 40, 4, [(.read, p.state + BitVec.ofNat 64 off, 8)]⟩]

set_option maxHeartbeats 1000000 in
theorem read_next {os : OS} {load : Quic.Put24.Contract.Load os.profile} {a : Invocation os}
    {s : State} (entry : Loaded load a) (ctl : Control a s) (pc : s.pc = pcAt (buffers a) 32)
    {off : Nat} (offFit : off + 8 ≤ a.extent) (head : reg s 10 = BitVec.ofNat 64 off) :
    let p := buffers a
    let next := readLE (stateBytes (bytes s.mem) p) off 8
    let t := updateRead s
    Steps p.entry p.heapEntry (updateReadTrace p off) s t ∧
    t.pc = pcAt p 44 ∧ Control a t ∧ t.mem = s.mem ∧ reg t 0 = p.state ∧
    reg t 9 = reg s 9 ∧ reg t 10 = reg s 10 ∧ reg t 11 = BitVec.ofNat 64 next := by
  let p := buffers a
  let next := readLE (stateBytes (bytes s.mem) p) off 8
  let s8 := scalar s 8
  let s9 := scalar s8 9
  let s10 := scalar s9 10
  have img := ctl.image entry
  have reg0 : reg s8 0 = p.state := by
    change s.mem.read64 (s.sp + 16) = _
    rw [ctl.sp]
    exact ctl.saved.state
  have atNext : reg s9 11 = p.state + BitVec.ofNat 64 off := by
    change reg s8 0 + reg s 10 = _
    rw [reg0, head]
  have pc8 : s8.pc = pcAt p 36 := by
    change s.pc + 4 = _
    rw [pc]
    change p.entry + 32 + 4 = p.entry + 36
    bv_omega
  have pc9 : s9.pc = pcAt p 40 := by
    change s8.pc + 4 = _
    rw [pc8]
    change p.entry + 36 + 4 = p.entry + 40
    bv_omega
  have pc10 : s10.pc = pcAt p 44 := by
    change s9.pc + 4 = _
    rw [pc9]
    change p.entry + 40 + 4 = p.entry + 44
    bv_omega
  have grant8 : Grant s 8 := by
    change s.spAligned = true ∧ s.mem.canRead (s.sp + 16) 8 = true
    rw [ctl.sp]
    exact ⟨spAligned_of_mod _ (ctl.sp.symm ▸ frame_mod entry.geometry entry.stackAligned),
      read_at_frame ctl entry 16 (by decide)⟩
  have grant10 : Grant s9 10 := by
    change s.mem.canRead (reg s9 11) 8 = true
    rw [atNext]
    exact ctl.read entry _ _ (Or.inl (state_inside entry.geometry.stateValid offFit (by decide)))
  have live8 : s8.status = .Running := ctl.live
  have live9 : s9.status = .Running := ctl.live
  have reached : Steps p.entry p.heapEntry (updateReadTrace p off) s s10 := by
    have exec := scalarStep (callee := p.heapEntry) (s := s) ⟨8, by decide⟩ img ctl.live
      pc grant8 (scalarStep (s := s8) ⟨9, by decide⟩ img live8 pc8 trivial
        (scalarStep (s := s9) ⟨10, by decide⟩ img live9 pc9 grant10 (.stop s10)))
    have o8 : observe p.entry 8 s = ⟨pcAt p 32, 4, [(.read, frame p + 16, 8)]⟩ := by
      unfold observe
      rw [ctl.sp]
      rfl
    have o10 : observe p.entry 10 s9 = ⟨pcAt p 40, 4, [(.read, p.state + BitVec.ofNat 64 off, 8)]⟩ := by
      unfold observe
      rw [atNext]
      rfl
    change Steps p.entry p.heapEntry (observe p.entry 8 s :: observe p.entry 9 s8 ::
      observe p.entry 10 s9 :: []) s s10 at exec
    rw [o8, o10] at exec
    exact exec
  refine ⟨reached, pc10, ?_, rfl, reg0, rfl, rfl, ?_⟩
  · apply ctl.keep (t := s10) rfl rfl rfl rfl _ rfl
    intro j hi _ _
    have n0 : j ≠ 0#5 := by intro eq; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hi
    have n11 : j ≠ 11#5 := by intro eq; subst j; exact (by decide : ¬ 18 ≤ (11#5).toNat) hi
    change (((s.regs.write 0 (s.mem.read64 (s.sp + 16))).write 11 (reg s8 0 + reg s 10)).write 11
      (s.mem.read64 (reg s9 11))).read j = _
    simp [RegFile.read, RegFile.write, n0, n11]
  · change s.mem.read64 (reg s9 11) = BitVec.ofNat 64 next
    rw [atNext]
    have nat := read_arena s.mem entry.geometry.stateValid offFit
    change (s.mem.read64 (p.state + BitVec.ofNat 64 off)).toNat = next at nat
    rw [← nat]
    simp

end Quic.StreamDropRx.ARM64
