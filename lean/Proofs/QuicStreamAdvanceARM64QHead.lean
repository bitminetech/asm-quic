import Proofs.QuicStreamAdvanceARM64Absorb

namespace Quic.StreamAdvance.ARM64

open Arm64 Quic.Baseline Quic.StreamAdvance.Registered
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (readLE)

def headAddress (p : Buffers) (stream : Nat) : Address :=
  p.state + BitVec.ofNat 64 (StreamAdvance.headField stream)

def testHead (s : State) : State := scalar (scalar (scalar s 21) 22) 23

def testTrace (p : Buffers) (stream : Nat) : List Event :=
  [⟨pcAt p 84, 4, [(.read, frame p + 24, 8)]⟩,
    ⟨pcAt p 88, 4, [(.read, headAddress p stream, 8)]⟩, ⟨pcAt p 92, 4, []⟩]

set_option maxHeartbeats 1000000 in
theorem test_head {os : OS} {load : Quic.Put24.Contract.Load os.profile} {a : Invocation os}
    {s : State} (entry : Loaded load a) (ctl : Control a s) (pc : s.pc = pcAt (buffers a) 84) :
    let p := buffers a
    let stream := offsetWord (bytes a.initial.mem) p
    let off := readLE (stateBytes (bytes s.mem) p) (StreamAdvance.headField stream) 8
    let t := testHead s
    Steps p.entry p.heapEntry (testTrace p stream) s t ∧
    t.pc = pcAt p (if off = 0 then 164 else 96) ∧ Control a t ∧ t.mem = s.mem ∧
    reg t 9 = p.state + BitVec.ofNat 64 stream ∧ reg t 10 = BitVec.ofNat 64 off := by
  let p := buffers a
  let stream := offsetWord (bytes a.initial.mem) p
  let off := readLE (stateBytes (bytes s.mem) p) (StreamAdvance.headField stream) 8
  let s5 := scalar s 21
  let s6 := scalar s5 22
  let s7 := scalar s6 23
  have img := ctl.image entry
  have align : s.spAligned = true := spAligned_of_mod _ (ctl.sp.symm ▸
    frame_mod entry.geometry entry.stackAligned)
  have at9 : reg s5 9 = p.state + BitVec.ofNat 64 stream := by
    change s.mem.read64 (s.sp + 24) = _
    rw [ctl.sp]
    exact ctl.saved.stream
  have atHead : reg s5 9 + 72 = headAddress p stream := by
    rw [at9]
    change p.state + BitVec.ofNat 64 stream + BitVec.ofNat 64 72 = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have at10 : reg s6 10 = BitVec.ofNat 64 off := by
    change s.mem.read64 (reg s5 9 + 72) = _
    rw [atHead]
    have nat := read_arena s.mem entry.geometry.stateValid (off := StreamAdvance.headField stream)
      (streamHeadFits a)
    change (s.mem.read64 (headAddress p stream)).toNat = off at nat
    rw [← nat]
    simp
  have hZero : (reg s6 10 = 0) ↔ off = 0 := by
    have nat : (reg s6 10).toNat = off := by
      change (s.mem.read64 (reg s5 9 + 72)).toNat = _
      rw [atHead]
      exact read_arena s.mem entry.geometry.stateValid (streamHeadFits a)
    constructor
    · intro zero; rw [← nat, zero]; decide
    · intro zero; rw [at10, zero]; rfl
  have pc5 : s5.pc = pcAt p 88 := by
    change s.pc + 4 = _
    rw [pc]
    change p.entry + 84 + 4 = p.entry + 88
    bv_omega
  have pc6 : s6.pc = pcAt p 92 := by
    change s5.pc + 4 = _
    rw [pc5]
    change p.entry + 88 + 4 = p.entry + 92
    bv_omega
  have grant5 : Grant s 21 := by
    change s.spAligned = true ∧ s.mem.canRead (s.sp + 24) 8 = true
    rw [ctl.sp]
    exact ⟨align, read_at_frame ctl entry 24 (by decide)⟩
  have grant6 : Grant s5 22 := by
    change s.mem.canRead (reg s5 9 + 72) 8 = true
    rw [atHead]
    exact ctl.read entry _ _ (Or.inl (state_inside entry.geometry.stateValid (streamHeadFits a) (by decide)))
  have live5 : s5.status = .Running := ctl.live
  have live6 : s6.status = .Running := ctl.live
  have reached : Steps p.entry p.heapEntry (testTrace p stream) s s7 := by
    have exec := scalarStep (callee := p.heapEntry) (s := s) ⟨21, by decide⟩ img ctl.live
      pc grant5 (scalarStep (s := s5) ⟨22, by decide⟩ img live5 pc5 grant6
        (scalarStep (s := s6) ⟨23, by decide⟩ img live6 pc6 trivial (.stop s7)))
    have o5 : observe p.entry 21 s = ⟨pcAt p 84, 4, [(.read, frame p + 24, 8)]⟩ := by
      unfold observe
      rw [ctl.sp]
      rfl
    have o6 : observe p.entry 22 s5 = ⟨pcAt p 88, 4, [(.read, headAddress p stream, 8)]⟩ := by
      unfold observe
      rw [atHead]
      rfl
    change Steps p.entry p.heapEntry (observe p.entry 21 s :: observe p.entry 22 s5 ::
      observe p.entry 23 s6 :: []) s s7 at exec
    rw [o5, o6] at exec
    exact exec
  have choose : s7 = if reg s6 10 = 0 then s6.setPC (s6.pc + 72) else s6.advancePC := rfl
  have k : Control a s6 := by
    apply ctl.keep (t := s6) rfl rfl rfl rfl _ rfl
    intro j hi _ _
    have n9 : j ≠ 9#5 := by intro eq; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hi
    have n10 : j ≠ 10#5 := by intro eq; subst j; exact (by decide : ¬ 18 ≤ (10#5).toNat) hi
    change ((s.regs.write 9 (s.mem.read64 (s.sp + 24))).write 10
      (s.mem.read64 (reg s5 9 + 72))).read j = _
    simp [RegFile.read, RegFile.write, n9, n10]
  have keep9 : reg s6 9 = reg s5 9 := rfl
  change Steps p.entry p.heapEntry (testTrace p stream) s s7 ∧
    s7.pc = pcAt p (if off = 0 then 164 else 96) ∧ Control a s7 ∧ s7.mem = s.mem ∧
    reg s7 9 = p.state + BitVec.ofNat 64 stream ∧ reg s7 10 = BitVec.ofNat 64 off
  refine ⟨reached, ?_⟩
  rw [choose]
  by_cases zero : off = 0
  · rw [if_pos zero, if_pos (hZero.mpr zero)]
    refine ⟨?_, k.keep (t := s6.setPC (s6.pc + 72)) rfl rfl rfl rfl (fun _ _ _ _ => rfl) rfl, rfl, keep9.trans at9, at10⟩
    change s6.pc + 72 = _
    rw [pc6]
    change p.entry + 92 + 72 = p.entry + 164
    bv_omega
  · rw [if_neg zero, if_neg (fun z => zero (hZero.mp z))]
    refine ⟨?_, k.keep (t := s6.advancePC) rfl rfl rfl rfl (fun _ _ _ _ => rfl) rfl, rfl, keep9.trans at9, at10⟩
    change s6.pc + 4 = _
    rw [pc6]
    change p.entry + 92 + 4 = p.entry + 96
    bv_omega

end Quic.StreamAdvance.ARM64
