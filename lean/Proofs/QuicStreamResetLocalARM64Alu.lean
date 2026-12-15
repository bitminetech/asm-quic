import Proofs.QuicStreamResetLocalARM64Branch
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


theorem markReset (e : Loaded l a) (ctl : Control a s)
    (pc : s.pc = (buffers a).entry + 36) (pointer : reg s 3 = streamPtr a) (f : Address)
    (word : reg s 9 = f) :
    let p := buffers a
    ∃ t, Steps p.entry [⟨p.entry + 36,4,[]⟩,⟨p.entry + 40,4,[]⟩] s t ∧
      t.pc = (buffers a).entry + 44 ∧ Control a t ∧ reg t 3 = streamPtr a ∧
      reg t 9 = f ||| 18944 ∧ current a t = current a s := by
  let p := buffers a
  let u := scalar s 9
  have next : u.pc = p.entry + 40 := by
    change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]; rfl
  let t := scalar u 10
  have ran := scalarStep (s := s) ⟨9,by decide⟩ (ctl.image e) ctl.live pc trivial
    (scalarStep (s := u) ⟨10,by decide⟩ (ctl.image e) ctl.live next trivial (.stop t))
  refine ⟨t,ran,?_,ctl.keep e rfl rfl rfl ?_ rfl rfl
    (StreamDrop.ARM64.MemoryFrame.refl _ _),pointer,?_,rfl⟩
  · change u.pc + 4 = _
    rw [next,BitVec.add_assoc]; rfl
  · intro j high _ _
    have h : j ≠ 9#5 := by intro z; subst j; simp at high
    have k : j ≠ 10#5 := by intro z; subst j; simp at high
    change ((s.regs.write 10 _).write 9 _).read j = _
    simp [RegFile.write,RegFile.read,h,k]
  · rw [← word]
    rfl

theorem markStop (e : Loaded l a) (ctl : Control a s)
    (pc : s.pc = (buffers a).entry + 52) (pointer : reg s 3 = streamPtr a) (f : Address)
    (word : reg s 9 = f) :
    let p := buffers a
    ∃ t, Steps p.entry [⟨p.entry + 52,4,[]⟩,⟨p.entry + 56,4,[]⟩] s t ∧
      t.pc = (buffers a).entry + 60 ∧ Control a t ∧ reg t 3 = streamPtr a ∧
      reg t 9 = f ||| 1280 ∧ current a t = current a s := by
  let p := buffers a
  let u := scalar s 13
  have next : u.pc = p.entry + 56 := by
    change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]; rfl
  let t := scalar u 14
  have ran := scalarStep (s := s) ⟨13,by decide⟩ (ctl.image e) ctl.live pc trivial
    (scalarStep (s := u) ⟨14,by decide⟩ (ctl.image e) ctl.live next trivial (.stop t))
  refine ⟨t,ran,?_,ctl.keep e rfl rfl rfl ?_ rfl rfl
    (StreamDrop.ARM64.MemoryFrame.refl _ _),pointer,?_,rfl⟩
  · change u.pc + 4 = _
    rw [next,BitVec.add_assoc]; rfl
  · intro j high _ _
    have h : j ≠ 9#5 := by intro z; subst j; simp at high
    have k : j ≠ 10#5 := by intro z; subst j; simp at high
    change ((s.regs.write 10 _).write 9 _).read j = _
    simp [RegFile.write,RegFile.read,h,k]
  · rw [← word]
    rfl

theorem clearPending (e : Loaded l a) (ctl : Control a s)
    (pc : s.pc = (buffers a).entry + 60) (pointer : reg s 3 = streamPtr a) (f : Address)
    (word : reg s 9 = f) :
    let p := buffers a
    ∃ t, Steps p.entry [⟨p.entry + 60,4,[]⟩] s t ∧
      t.pc = (buffers a).entry + 64 ∧ Control a t ∧ reg t 3 = streamPtr a ∧
      reg t 9 = f &&& (-13) ∧ current a t = current a s := by
  let p := buffers a
  let t := scalar s 15
  have ran := scalarStep (s := s) ⟨15,by decide⟩ (ctl.image e) ctl.live pc trivial
    (.stop t)
  refine ⟨t,ran,?_,ctl.keep e rfl rfl rfl ?_ rfl rfl
    (StreamDrop.ARM64.MemoryFrame.refl _ _),pointer,?_,rfl⟩
  · change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]; rfl
  · intro j high _ _
    have h : j ≠ 9#5 := by intro z; subst j; simp at high
    change (s.regs.write 9 _).read j = _
    simp [RegFile.write,RegFile.read,h]
  · rw [← word]
    rfl

end Quic.StreamResetLocal.ARM64
