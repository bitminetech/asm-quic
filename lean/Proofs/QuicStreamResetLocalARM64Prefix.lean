import Proofs.QuicStreamResetLocalARM64State
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalARM64Entry

namespace Quic.StreamResetLocal.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State} {p : Buffers}

def prefixTrace (p : Buffers) : List Event :=
  [⟨p.entry + 0,4,[(.write,p.frame,16)]⟩,⟨p.entry+4,4,[]⟩,⟨p.entry+8,4,[(.read,p.offset,8)]⟩,
   ⟨p.entry+12,4,[]⟩,⟨p.entry+16,4,[(.read,p.error,8)]⟩]

theorem start (e : Loaded l a) :
    let p := buffers a
    ∃ t, Steps p.entry (prefixTrace p) a.initial t ∧
      t.pc = p.entry + 20 ∧ Control a t ∧
      reg t 3 = streamPtr a ∧ reg t 4 = BitVec.ofNat 64 (errorCode a) ∧
      ∀ i < p.extent, current a t i = original a i := by
  let p := buffers a
  let s := a.initial
  have g : Geometry os.profile p := e.geometry
  have entryPC : s.pc = p.entry := e.pc.trans e.link.parent.symm
  have img := e.wrapperImage
  rw [← e.link.parent] at img
  let s0 := scalar s 0
  let s1 := scalar s0 1
  let s2 := scalar s1 2
  let s3 := scalar s2 3
  let s4 := scalar s3 4
  have sp : s.sp = p.sp := e.sp
  have f0 : ∀ i < 8, p.stackWrite.Contains (p.frame + BitVec.ofNat 64 i) := by
    have fit := g.stackMem (d := 0) (by decide)
    rw [show p.frame + BitVec.ofNat 64 0 = p.frame from BitVec.add_zero _] at fit
    exact fit
  have mem0 : s0.mem = (s.mem.write64 p.frame (reg s 29)).write64 (p.frame+8) (reg s 30) := by
    change (s.mem.write64 (s.sp-16) _).write64 (s.sp-16+8) _ = _
    rw [sp]; rfl
  have writes : MemoryFrame p.stackWrite.Contains s.mem s0.mem := by
    rw [mem0]
    exact (StreamDrop.ARM64.MemoryFrame.word _ _ _ f0).trans
      (StreamDrop.ARM64.MemoryFrame.word _ _ _ (g.stackMem (d := 8) (by decide)))
  have f : MemoryFrame (allowed p) s.mem s0.mem := writes.weaken fun _ hit => Or.inr hit
  have img0 := currentImage e f
  have grant0 : Grant s 0 := by
    change s.spAligned = true ∧ s.mem.canWrite (s.sp-16) 8 = true ∧ s.mem.canWrite (s.sp-16+8) 8 = true
    rw [sp]
    refine ⟨spAligned_of_mod _ e.stackAligned,e.writable _ _ (.inr ?_),e.writable _ _ (.inr ?_)⟩
    · have fit := g.stackInside (d := 0) (by decide)
      rw [show p.frame + BitVec.ofNat 64 0 = p.frame from BitVec.add_zero _] at fit
      exact fit
    · exact g.stackInside (d := 8) (by decide)
  have grant2 : Grant s1 2 := by
    change s0.mem.canRead (reg a.initial 1) 8 = true
    rw [e.arg1]
    exact f.readable _ _ (e.readable _ _ (.inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)))
  have grant4 : Grant s3 4 := by
    change s0.mem.canRead (reg a.initial 2) 8 = true
    rw [e.arg2]
    exact f.readable _ _ (e.readable _ _ (.inr (.inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩))))
  have pc0 : s0.pc = p.entry + 4 := by
    change s.pc + 4 = _
    rw [entryPC]
  have pc1 : s1.pc = p.entry + 8 := by
    change s0.pc + 4 = _
    rw [pc0]; bv_omega
  have pc2 : s2.pc = p.entry + 12 := by
    change s1.pc + 4 = _
    rw [pc1]; bv_omega
  have pc3 : s3.pc = p.entry + 16 := by
    change s2.pc + 4 = _
    rw [pc2]; bv_omega
  have pc4 : s4.pc = p.entry + 20 := by
    change s3.pc + 4 = _
    rw [pc3]; bv_omega
  have off : s0.mem.read64 p.offset = BitVec.ofNat 64 (origin a) := by
    rw [keepInput e f p.offset (Or.inl rfl)]
    have h : origin a = (s.mem.read64 p.offset).toNat := Quic.HeapAlloc.ARM64.le64 _ _ g.offsetValid
    rw [h,BitVec.ofNat_toNat]; rfl
  have err : s0.mem.read64 p.error = BitVec.ofNat 64 (errorCode a) := by
    rw [keepInput e f p.error (Or.inr rfl)]
    have h : errorCode a = (s.mem.read64 p.error).toNat := Quic.HeapAlloc.ARM64.le64 _ _ g.errorValid
    rw [h,BitVec.ofNat_toNat]; rfl
  have path : Steps p.entry (prefixTrace p) s s4 := by
    have run := scalarStep (s := s) ⟨0,by decide⟩ img e.live
      (show s.pc = p.entry + BitVec.ofNat 64 (4*0) by simpa using entryPC) grant0
      (scalarStep (s := s0) ⟨1,by decide⟩ img0 e.live
      pc0 trivial
      (scalarStep (s := s1) ⟨2,by decide⟩ img0 e.live
      pc1 grant2
      (scalarStep (s := s2) ⟨3,by decide⟩ img0 e.live
      pc2 trivial
      (scalarStep (s := s3) ⟨4,by decide⟩ img0 e.live
      pc3 grant4 (.stop s4)))))
    have h1 : observe p.entry 2 s1 = ⟨p.entry+8,4,[(.read,p.offset,8)]⟩ := by
      change Event.mk _ _ [(.read,reg a.initial 1,8)] = _
      rw [e.arg1]; rfl
    have h2 : observe p.entry 4 s3 = ⟨p.entry+16,4,[(.read,p.error,8)]⟩ := by
      change Event.mk _ _ [(.read,reg a.initial 2,8)] = _
      rw [e.arg2]; rfl
    have h0 : observe p.entry 0 s = ⟨p.entry+0,4,[(.write,p.frame,16)]⟩ := by
      change Event.mk _ _ [(.write,s.sp-16,16)] = _
      rw [sp]; rfl
    rw [h0,h1,h2] at run
    exact run
  refine ⟨s4,path,pc4,?_,?_,?_,?_⟩
  · refine ⟨?_,e.live,rfl,?_,e.arg0,e.arg1,?_,?_,f⟩
    · change s.sp - 16 = p.frame
      rw [sp]; rfl
    · intro j high h29 h30
      have h3 : j ≠ 3#5 := by intro z; subst j; simp at high
      have h4 : j ≠ 4#5 := by intro z; subst j; simp at high
      change ((((s.regs.write 29 s0.sp).write 3 _).write 3 _).write 4 _).read j = _
      simp [RegFile.read,RegFile.write,h29,h3,h4,s]
    · change s0.mem.read64 p.frame = _
      rw [mem0]
      have j := stack_keep g (s.mem.write64 p.frame (reg s 29)) 0 8 (by decide) (by decide) (Or.inl (by decide)) (reg s 30)
      have w := stack_written g s.mem 0 (by decide) (reg s 29)
      rw [show p.frame + BitVec.ofNat 64 0 = p.frame from BitVec.add_zero _] at j w
      exact j.trans w
    · change s0.mem.read64 (p.frame+8) = _
      rw [mem0]
      exact stack_written g _ 8 (by decide) _
  · change reg a.initial 0 + s0.mem.read64 (reg a.initial 1) = _
    rw [e.arg0,e.arg1,off]
  · change s0.mem.read64 (reg a.initial 2) = _
    rw [e.arg2]; exact err
  · exact writes.state (p := p.drop os.profile) g.stateValid
      (fun v st stack => g.stateApart (p.stackRead os.profile) (by simp) v st (writable_readable _ stack))

end Quic.StreamResetLocal.ARM64
