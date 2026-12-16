import Proofs.QuicDiscardSpaceARM64Spill
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


def firstTrace (p : Buffers) : List Event :=
  [⟨p.entry + 0,4,[(.write,slot p 0,16)]⟩,
   ⟨p.entry + 4,4,[]⟩,
   ⟨p.entry + 8,4,[(.write,slot p 16,16)]⟩,
   ⟨p.entry + 12,4,[(.write,slot p 32,16)]⟩,
   ⟨p.entry + 16,4,[(.write,slot p 48,16)]⟩,
   ⟨p.entry + 20,4,[(.write,slot p 64,16)]⟩,
   ⟨p.entry + 24,4,[(.write,slot p 80,16)]⟩]

def first (_base : Address) (s : State) :=
  (scalar (scalar (scalar (scalar (scalar (scalar (scalar s 0) 1) 2) 3) 4) 5) 6)

theorem first_run (e : Loaded l a) :
    let p := buffers a
    let s := a.initial
    let u := first p.entry s
    Steps p.entry (firstTrace p) s u ∧
    u.pc = p.entry + 28 ∧ u.sp = frame p ∧ u.status = .Running ∧
    u.mem = save p s s.mem := by
  let p := buffers a
  let b := p.entry
  let s := a.initial
  have g : Geometry os.profile p := e.geometry
  have image : HasImage p.entry s.mem := by
    simpa only [p,buffers,e.caller] using e.wrapperImage
  have pc : s.pc = p.entry + 0 := by
    simpa [p,buffers,e.caller] using e.pc
  have align : (frame p).toNat % 16 = 0 := by
    have h := g.frame_align (by cases os <;> exact e.stackAligned)
    rw [frame_base] at h
    exact h
  let m1 := s.mem.write64 (slot p 0) (reg s 29)
  let m2 := m1.write64 (slot p 8) (reg s 30)
  let m3 := m2.write64 (slot p 16) (reg s 19)
  let m4 := m3.write64 (slot p 24) (reg s 20)
  let m5 := m4.write64 (slot p 32) (reg s 21)
  let m6 := m5.write64 (slot p 40) (reg s 22)
  let m7 := m6.write64 (slot p 48) (reg s 23)
  let m8 := m7.write64 (slot p 56) (reg s 24)
  let m9 := m8.write64 (slot p 64) (reg s 25)
  let m10 := m9.write64 (slot p 72) (reg s 26)
  let m11 := m10.write64 (slot p 80) (reg s 27)
  let m12 := m11.write64 (slot p 88) (reg s 28)
  let s0 := scalar s 0
  have im0 : HasImage p.entry s.mem := by
    exact image
  have grant0 : Grant s 0 := by
    change s.spAligned = true ∧ s.mem.canWrite (frame p) 8 = true ∧
      s.mem.canWrite ((frame p) + 8) 8 = true
    refine ⟨spAligned_of_mod _ e.stackAligned,e.writable _ _ (Or.inr ?_),e.writable _ _ (Or.inr ?_)⟩
    · simpa [frame] using stack_room g 0 8 (by decide) (by decide)
    · exact stack_room g 8 8 (by decide) (by decide)
  have pc0 : s0.pc = p.entry + 4 := by
    change s.pc + 4 = _
    rw [pc]
    bv_omega
  have mf1 : MemoryFrame (p.stackWrite os.profile).Contains s.mem m1 :=
    (stack_word g 0 (by decide) s.mem (reg s 29))
  have mf2 : MemoryFrame (p.stackWrite os.profile).Contains s.mem m2 :=
    mf1.trans (stack_word g 8 (by decide) m1 (reg s 30))
  have mem0 : s0.mem = m2 := by
    change (s.mem.write64 (frame p) (reg s 29)).write64 ((frame p) + 8) (reg s 30) = _
    rw [show (frame p) + 8 = slot p 8 by unfold slot; bv_omega, show frame p = slot p 0 by simp [slot]]
  have r0 : Steps p.entry [⟨p.entry + 0,4,[(.write,slot p 0,16)]⟩] s s0 := by
    have path := scalarStep (s := s) ⟨0, by decide⟩ im0 e.live pc grant0 (.stop s0)
    simpa [observe, slot, frame, p, buffers,s] using path
  let s1 := scalar s0 1
  have im1 : HasImage p.entry s0.mem := by
    rw [mem0]
    exact image_preserved g image mf2
  have pc1 : s1.pc = p.entry + 8 := by
    change s0.pc + 4 = _
    rw [pc0]
    bv_omega
  have mem1 : s1.mem = m2 := by
    exact mem0
  have r1 : Steps p.entry [⟨p.entry + 4,4,[]⟩] s0 s1 := by
    have path := scalarStep (s := s0) ⟨1, by decide⟩ im1 e.live pc0 trivial (.stop s1)
    exact path
  let s2 := scalar s1 2
  have im2 : HasImage p.entry s1.mem := by
    rw [mem1]
    exact image_preserved g image mf2
  have grant2 : Grant s1 2 := by
    change s1.spAligned = true ∧ s1.mem.canWrite (frame p + 16) 8 = true ∧
      s1.mem.canWrite ((frame p + 16) + 8) 8 = true
    rw [mem1, mf2.writeable, mf2.writeable,
      show (frame p + 16) + 8 = frame p + 24 by bv_omega]
    refine ⟨spAligned_of_mod _ align,e.writable _ _ (Or.inr ?_),e.writable _ _ (Or.inr ?_)⟩
    · exact stack_room g 16 8 (by decide) (by decide)
    · exact stack_room g 24 8 (by decide) (by decide)
  have pc2 : s2.pc = p.entry + 12 := by
    change s1.pc + 4 = _
    rw [pc1]
    bv_omega
  have mf3 : MemoryFrame (p.stackWrite os.profile).Contains s.mem m3 :=
    mf2.trans (stack_word g 16 (by decide) m2 (reg s 19))
  have mf4 : MemoryFrame (p.stackWrite os.profile).Contains s.mem m4 :=
    mf3.trans (stack_word g 24 (by decide) m3 (reg s 20))
  have mem2 : s2.mem = m4 := by
    change (s1.mem.write64 (frame p + 16) (reg s 19)).write64 ((frame p + 16) + 8) (reg s 20) = _
    rw [mem1, show (frame p + 16) + 8 = slot p 24 by unfold slot; bv_omega]
    rfl
  have r2 : Steps p.entry [⟨p.entry + 8,4,[(.write,slot p 16,16)]⟩] s1 s2 := by
    have path := scalarStep (s := s1) ⟨2, by decide⟩ im2 e.live pc1 grant2 (.stop s2)
    exact path
  let s3 := scalar s2 3
  have im3 : HasImage p.entry s2.mem := by
    rw [mem2]
    exact image_preserved g image mf4
  have grant3 : Grant s2 3 := by
    change s2.spAligned = true ∧ s2.mem.canWrite (frame p + 32) 8 = true ∧
      s2.mem.canWrite ((frame p + 32) + 8) 8 = true
    rw [mem2, mf4.writeable, mf4.writeable,
      show (frame p + 32) + 8 = frame p + 40 by bv_omega]
    refine ⟨spAligned_of_mod _ align,e.writable _ _ (Or.inr ?_),e.writable _ _ (Or.inr ?_)⟩
    · exact stack_room g 32 8 (by decide) (by decide)
    · exact stack_room g 40 8 (by decide) (by decide)
  have pc3 : s3.pc = p.entry + 16 := by
    change s2.pc + 4 = _
    rw [pc2]
    bv_omega
  have mf5 : MemoryFrame (p.stackWrite os.profile).Contains s.mem m5 :=
    mf4.trans (stack_word g 32 (by decide) m4 (reg s 21))
  have mf6 : MemoryFrame (p.stackWrite os.profile).Contains s.mem m6 :=
    mf5.trans (stack_word g 40 (by decide) m5 (reg s 22))
  have mem3 : s3.mem = m6 := by
    change (s2.mem.write64 (frame p + 32) (reg s 21)).write64 ((frame p + 32) + 8) (reg s 22) = _
    rw [mem2, show (frame p + 32) + 8 = slot p 40 by unfold slot; bv_omega]
    rfl
  have r3 : Steps p.entry [⟨p.entry + 12,4,[(.write,slot p 32,16)]⟩] s2 s3 := by
    have path := scalarStep (s := s2) ⟨3, by decide⟩ im3 e.live pc2 grant3 (.stop s3)
    exact path
  let s4 := scalar s3 4
  have im4 : HasImage p.entry s3.mem := by
    rw [mem3]
    exact image_preserved g image mf6
  have grant4 : Grant s3 4 := by
    change s3.spAligned = true ∧ s3.mem.canWrite (frame p + 48) 8 = true ∧
      s3.mem.canWrite ((frame p + 48) + 8) 8 = true
    rw [mem3, mf6.writeable, mf6.writeable,
      show (frame p + 48) + 8 = frame p + 56 by bv_omega]
    refine ⟨spAligned_of_mod _ align,e.writable _ _ (Or.inr ?_),e.writable _ _ (Or.inr ?_)⟩
    · exact stack_room g 48 8 (by decide) (by decide)
    · exact stack_room g 56 8 (by decide) (by decide)
  have pc4 : s4.pc = p.entry + 20 := by
    change s3.pc + 4 = _
    rw [pc3]
    bv_omega
  have mf7 : MemoryFrame (p.stackWrite os.profile).Contains s.mem m7 :=
    mf6.trans (stack_word g 48 (by decide) m6 (reg s 23))
  have mf8 : MemoryFrame (p.stackWrite os.profile).Contains s.mem m8 :=
    mf7.trans (stack_word g 56 (by decide) m7 (reg s 24))
  have mem4 : s4.mem = m8 := by
    change (s3.mem.write64 (frame p + 48) (reg s 23)).write64 ((frame p + 48) + 8) (reg s 24) = _
    rw [mem3, show (frame p + 48) + 8 = slot p 56 by unfold slot; bv_omega]
    rfl
  have r4 : Steps p.entry [⟨p.entry + 16,4,[(.write,slot p 48,16)]⟩] s3 s4 := by
    have path := scalarStep (s := s3) ⟨4, by decide⟩ im4 e.live pc3 grant4 (.stop s4)
    exact path
  let s5 := scalar s4 5
  have im5 : HasImage p.entry s4.mem := by
    rw [mem4]
    exact image_preserved g image mf8
  have grant5 : Grant s4 5 := by
    change s4.spAligned = true ∧ s4.mem.canWrite (frame p + 64) 8 = true ∧
      s4.mem.canWrite ((frame p + 64) + 8) 8 = true
    rw [mem4, mf8.writeable, mf8.writeable,
      show (frame p + 64) + 8 = frame p + 72 by bv_omega]
    refine ⟨spAligned_of_mod _ align,e.writable _ _ (Or.inr ?_),e.writable _ _ (Or.inr ?_)⟩
    · exact stack_room g 64 8 (by decide) (by decide)
    · exact stack_room g 72 8 (by decide) (by decide)
  have pc5 : s5.pc = p.entry + 24 := by
    change s4.pc + 4 = _
    rw [pc4]
    bv_omega
  have mf9 : MemoryFrame (p.stackWrite os.profile).Contains s.mem m9 :=
    mf8.trans (stack_word g 64 (by decide) m8 (reg s 25))
  have mf10 : MemoryFrame (p.stackWrite os.profile).Contains s.mem m10 :=
    mf9.trans (stack_word g 72 (by decide) m9 (reg s 26))
  have mem5 : s5.mem = m10 := by
    change (s4.mem.write64 (frame p + 64) (reg s 25)).write64 ((frame p + 64) + 8) (reg s 26) = _
    rw [mem4, show (frame p + 64) + 8 = slot p 72 by unfold slot; bv_omega]
    rfl
  have r5 : Steps p.entry [⟨p.entry + 20,4,[(.write,slot p 64,16)]⟩] s4 s5 := by
    have path := scalarStep (s := s4) ⟨5, by decide⟩ im5 e.live pc4 grant5 (.stop s5)
    exact path
  let s6 := scalar s5 6
  have im6 : HasImage p.entry s5.mem := by
    rw [mem5]
    exact image_preserved g image mf10
  have grant6 : Grant s5 6 := by
    change s5.spAligned = true ∧ s5.mem.canWrite (frame p + 80) 8 = true ∧
      s5.mem.canWrite ((frame p + 80) + 8) 8 = true
    rw [mem5, mf10.writeable, mf10.writeable,
      show (frame p + 80) + 8 = frame p + 88 by bv_omega]
    refine ⟨spAligned_of_mod _ align,e.writable _ _ (Or.inr ?_),e.writable _ _ (Or.inr ?_)⟩
    · exact stack_room g 80 8 (by decide) (by decide)
    · exact stack_room g 88 8 (by decide) (by decide)
  have pc6 : s6.pc = p.entry + 28 := by
    change s5.pc + 4 = _
    rw [pc5]
    bv_omega
  have mf11 : MemoryFrame (p.stackWrite os.profile).Contains s.mem m11 :=
    mf10.trans (stack_word g 80 (by decide) m10 (reg s 27))
  have mf12 : MemoryFrame (p.stackWrite os.profile).Contains s.mem m12 :=
    mf11.trans (stack_word g 88 (by decide) m11 (reg s 28))
  have mem6 : s6.mem = m12 := by
    change (s5.mem.write64 (frame p + 80) (reg s 27)).write64 ((frame p + 80) + 8) (reg s 28) = _
    rw [mem5, show (frame p + 80) + 8 = slot p 88 by unfold slot; bv_omega]
    rfl
  have r6 : Steps p.entry [⟨p.entry + 24,4,[(.write,slot p 80,16)]⟩] s5 s6 := by
    have path := scalarStep (s := s5) ⟨6, by decide⟩ im6 e.live pc5 grant6 (.stop s6)
    exact path
  refine ⟨r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))), pc6, rfl, e.live, mem6⟩

end Quic.DiscardSpace.Machine.ARM64
