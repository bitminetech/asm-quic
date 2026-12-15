import Proofs.QuicStreamAdvanceARM64Geometry

namespace Quic.StreamAdvance.ARM64

open Arm64 Quic.Baseline Quic.StreamAdvance.Registered
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc (readLE)

structure Saved (p : Buffers) (initial : State) (stream : Nat) (m : Memory) : Prop where
  fp : m.read64 (frame p) = reg initial 29
  lr : m.read64 (frame p + 8) = reg initial 30
  state : m.read64 (frame p + 16) = p.state
  stream : m.read64 (frame p + 24) = p.state + BitVec.ofNat 64 stream

def pcAt (p : Buffers) (off : Nat) : Address := p.entry + BitVec.ofNat 64 off

theorem stack_outside_wrapper {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    (i : Nat) (fit : i < 212) : ¬ (p.stackRead os.profile).Contains (pcAt p i) := by
  intro inside
  apply geo.stackApart (p.code os.profile) (by simp) _ inside
  exact address_inside p.entry geo.codeValid (by change i < (p.code os.profile).size; rwa [code_size])

theorem stack_outside_callee {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    (i : Nat) (fit : i < 240) :
    ¬ (p.stackRead os.profile).Contains (p.heapEntry + BitVec.ofNat 64 i) := by
  intro inside
  apply geo.stackApart (p.callee os.profile) (by simp) _ inside
  exact address_inside p.heapEntry geo.heapCodeValid (by
    change i < (p.callee os.profile).size; rwa [callee_size])

def prologue (s : State) : State :=
  scalar (scalar (scalar (scalar (scalar s 0) 1) 2) 3) 4

def prologueTrace (p : Buffers) : List Event :=
  [⟨pcAt p 0, 4, [(.write, frame p, 16)]⟩, ⟨pcAt p 4, 4, []⟩,
    ⟨pcAt p 8, 4, [(.read, p.offset, 8)]⟩, ⟨pcAt p 12, 4, []⟩,
    ⟨pcAt p 16, 4, [(.write, frame p + 16, 16)]⟩]

theorem offset_read {os : OS} {a : Invocation os} (geo : Geometry os.profile (buffers a)) :
    (a.initial.mem.read64 (buffers a).offset).toNat = offsetWord (bytes a.initial.mem) (buffers a) := by
  exact (Quic.HeapAlloc.ARM64.le64 _ _ geo.offsetValid).symm

private theorem stack_saved {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    (s : State) (stream : Nat) :
    let b := frame p
    let m := (s.mem.write64 b (reg s 29)).write64 (b + BitVec.ofNat 64 8) (reg s 30)
    let u := (m.write64 (b + BitVec.ofNat 64 16) p.state).write64 (b + BitVec.ofNat 64 24)
      (p.state + BitVec.ofNat 64 stream)
    Saved p s stream u := by
  let b := frame p
  let x := s.mem.write64 b (reg s 29)
  let m := x.write64 (b + BitVec.ofNat 64 8) (reg s 30)
  let mid := m.write64 (b + BitVec.ofNat 64 16) p.state
  let value := p.state + BitVec.ofNat 64 stream
  let u := mid.write64 (b + BitVec.ofNat 64 24) value
  change Saved p s stream u
  have zero : b + BitVec.ofNat 64 0 = b := by change b + 0#64 = b; exact BitVec.add_zero b
  have protect (mem : Memory) (rd wr : Nat) (rFit : rd + 8 ≤ 48) (wFit : wr + 8 ≤ 48)
      (apart : rd + 8 ≤ wr ∨ wr + 8 ≤ rd) (v : Address) :=
    stack_keep geo mem rd wr rFit wFit apart v
  refine ⟨?_, ?_, ?_, stack_written geo mid 24 (by decide) value⟩
  · change u.read64 b = _
    have aa := protect mid 0 24 (by decide) (by decide) (by decide) value
    have bb := protect m 0 16 (by decide) (by decide) (by decide) p.state
    have cc := protect x 0 8 (by decide) (by decide) (by decide) (reg s 30)
    have dd := stack_written geo s.mem 0 (by decide) (reg s 29)
    rw [zero] at aa bb cc dd
    exact aa.trans (bb.trans (cc.trans dd))
  · exact (protect mid 8 24 (by decide) (by decide) (by decide) value).trans
      ((protect m 8 16 (by decide) (by decide) (by decide) p.state).trans
        (stack_written geo x 8 (by decide) (reg s 30)))
  · exact (protect mid 16 24 (by decide) (by decide) (by decide) value).trans
      (stack_written geo m 16 (by decide) p.state)

set_option maxHeartbeats 2000000 in
theorem prologue_run {os : OS} {load : Quic.Put24.Contract.Load os.profile} {a : Invocation os}
    (entry : Loaded load a) :
    let p := buffers a
    let s := a.initial
    let t := prologue s
    Steps p.entry p.heapEntry (prologueTrace p) s t ∧
    t.pc = pcAt p 20 ∧ t.sp = frame p ∧ t.status = .Running ∧ t.vregs = s.vregs ∧
    reg t 29 = frame p ∧
    (∀ j : BitVec 5, 18 ≤ j.toNat → j ≠ 29#5 → t.regs.read j = s.regs.read j) ∧
    MemoryFrame (p.stackRead os.profile).Contains s.mem t.mem ∧
    Saved p s (offsetWord (bytes s.mem) p) t.mem := by
  let p := buffers a
  let s := a.initial
  let b := p.entry
  let stk := frame p
  let s0 := scalar s 0
  let s1 := scalar s0 1
  let s2 := scalar s1 2
  let s3 := scalar s2 3
  let s4 := scalar s3 4
  have geo : Geometry os.profile p := entry.geometry
  have wimg : HasImage b s.mem := by simpa [b, p, buffers, entry.caller] using entry.wrapperImage
  have pc : s.pc = b := by simpa [b, p, buffers, entry.caller] using entry.pc
  have sp0 : s0.sp = stk := rfl
  have sp3 : s3.sp = stk := rfl
  have m0 : MemoryFrame (p.stackRead os.profile).Contains s.mem s0.mem := by
    change MemoryFrame _ s.mem ((s.mem.write64 stk (reg s 29)).write64 (stk + 8) (reg s 30))
    have first := stack_store geo s.mem 0 (by decide) (reg s 29)
    have second := stack_store geo (s.mem.write64 stk (reg s 29)) 8 (by decide) (reg s 30)
    have zero : stk + BitVec.ofNat 64 0 = stk := by change stk + (0 : Address) = stk; exact BitVec.add_zero stk
    change MemoryFrame _ s.mem (s.mem.write64 (stk + BitVec.ofNat 64 0) (reg s 29)) at first
    rw [zero] at first
    exact first.trans second
  have offsetFit : inside p.offsetRegion p.offset 8 := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have offsetSame : s0.mem.read64 p.offset = s.mem.read64 p.offset :=
    m0.read64 _ (fun i hi stack => geo.offsetApart _ (by simp)
      _ (Quic.HeapAlloc.Registered.offset_in geo.offsetValid offsetFit hi) stack)
  have streamNat := offset_read geo
  have streamVal : BitVec.ofNat 64 (offsetWord (bytes s.mem) p) = s.mem.read64 p.offset := by
    change (s.mem.read64 p.offset).toNat = offsetWord (bytes s.mem) p at streamNat
    rw [← streamNat]
    simp
  have reg9 : reg s3 9 = p.state + BitVec.ofNat 64 (offsetWord (bytes s.mem) p) := by
    change p.state + s0.mem.read64 p.offset = _
    rw [offsetSame, streamVal]
  have reg0 : reg s3 0 = p.state := rfl
  have s4mem : s4.mem = (s0.mem.write64 (stk + 16) p.state).write64 (stk + 24)
      (p.state + BitVec.ofNat 64 (offsetWord (bytes s.mem) p)) := by
    change (s0.mem.write64 (stk + 16) (reg s3 0)).write64 (stk + 16 + 8) (reg s3 9) = _
    rw [reg0, reg9, show stk + 16 + 8 = stk + 24 by bv_omega]
  have m4 : MemoryFrame (p.stackRead os.profile).Contains s.mem s4.mem := by
    rw [s4mem]
    exact m0.trans ((stack_store geo s0.mem 16 (by decide) p.state).trans
      (stack_store geo (s0.mem.write64 (stk + 16) p.state) 24 (by decide) _))
  have grant0 : Grant s 0 := by
    change s.spAligned = true ∧ s.mem.canWrite stk 8 = true ∧ s.mem.canWrite (stk + 8) 8 = true
    refine ⟨spAligned_of_mod _ entry.stackAligned, entry.writable _ _ (Or.inr ?_),
      entry.writable _ _ (Or.inr ?_)⟩
    · rw [stackWrite_arm, ← stackRead_arm]
      have fit := stack_inside geo (off := 0) (width := 8) (by decide) (by decide)
      rwa [show frame p + BitVec.ofNat 64 0 = stk by change stk + 0 = stk; simp] at fit
    · rw [stackWrite_arm, ← stackRead_arm]
      exact stack_inside geo (off := 8) (by decide) (by decide)
  have grant2 : Grant s1 2 := by
    change s0.mem.canRead p.offset 8 = true
    exact m0.readable _ _ (entry.readable _ _ (Or.inr (Or.inl offsetFit)))
  have grant4 : Grant s3 4 := by
    change s3.spAligned = true ∧ s0.mem.canWrite (stk + 16) 8 = true ∧
      s0.mem.canWrite (stk + 16 + 8) 8 = true
    rw [m0.writeable, m0.writeable, show stk + 16 + 8 = stk + 24 by bv_omega]
    refine ⟨spAligned_of_mod _ (sp3.symm ▸ frame_mod geo entry.stackAligned),
      entry.writable _ _ (Or.inr ?_), entry.writable _ _ (Or.inr ?_)⟩
    · rw [stackWrite_arm, ← stackRead_arm]
      exact stack_inside geo (off := 16) (by decide) (by decide)
    · rw [stackWrite_arm, ← stackRead_arm]
      exact stack_inside geo (off := 24) (by decide) (by decide)
  have pc0 : s0.pc = pcAt p 4 := by change s.pc + 4 = b + 4; rw [pc]
  have pc1 : s1.pc = pcAt p 8 := by change s0.pc + 4 = b + 8; rw [pc0]; unfold pcAt; change b + 4 + 4 = b + 8; bv_omega
  have pc2 : s2.pc = pcAt p 12 := by change s1.pc + 4 = b + 12; rw [pc1]; unfold pcAt; change b + 8 + 4 = b + 12; bv_omega
  have pc3 : s3.pc = pcAt p 16 := by change s2.pc + 4 = b + 16; rw [pc2]; unfold pcAt; change b + 12 + 4 = b + 16; bv_omega
  have pc4 : s4.pc = pcAt p 20 := by change s3.pc + 4 = b + 20; rw [pc3]; unfold pcAt; change b + 16 + 4 = b + 20; bv_omega
  have live0 : s0.status = .Running := entry.live
  have live1 : s1.status = .Running := entry.live
  have live2 : s2.status = .Running := entry.live
  have live3 : s3.status = .Running := entry.live
  have reached : Steps b p.heapEntry (prologueTrace p) s s4 := by
    have img0 := m0.wrapper wimg (stack_outside_wrapper geo)
    have exec := scalarStep (callee := p.heapEntry) ⟨0, by decide⟩ wimg entry.live
      (show s.pc = b + BitVec.ofNat 64 (4*0) by simpa using pc) grant0
      (scalarStep (s := s0) ⟨1, by decide⟩ img0 live0 pc0 trivial
        (scalarStep (s := s1) ⟨2, by decide⟩ img0 live1 pc1 grant2
          (scalarStep (s := s2) ⟨3, by decide⟩ img0 live2 pc2 trivial
            (scalarStep (s := s3) ⟨4, by decide⟩ img0 live3 pc3 grant4 (.stop s4)))))
    exact exec
  refine ⟨reached, pc4, sp3, entry.live, rfl, ?_, ?_, m4, ?_⟩
  · rfl
  · intro j high neq
    have neq0 : j ≠ 9#5 := by intro eq; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) high
    change (((s.regs.write 29 stk).write 9 (s0.mem.read64 p.offset)).write 9
      (p.state + s0.mem.read64 p.offset)).read j = _
    simp [RegFile.read, RegFile.write, neq, neq0, s]
  · change Saved p s (offsetWord (bytes s.mem) p) s4.mem
    rw [s4mem]
    exact stack_saved geo s (offsetWord (bytes s.mem) p)

end Quic.StreamAdvance.ARM64
