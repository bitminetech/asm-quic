import Proofs.QuicAppFramesMark
import Expected.QuicAppFramesX86MarkCall
import Proofs.QuicAppFramesX86MarkSites

namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {m : Bytes} {n : Nat}

structure BeforeMark (a : Invocation os) (m : Bytes) (n : Nat)
    (c : Control) (s : Cpu) : Prop where
  active : Active a s (callOffset (markCall c)) n
  bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)
  flags : s.regs.rdi = a.b.packet+40

def beforeMarkPC : Control → Nat
  | .done => 173
  | .response => 279
  | .retire => 476
  | .data => 661
  | .streams => 846

def markSetupLog (b : Buffers) : Control → List Event
  | .done => [⟨b.entry+173,4,[]⟩]
  | .response => [⟨b.entry+279,4,[]⟩]
  | .retire => [⟨b.entry+476,4,[]⟩]
  | .data => [⟨b.entry+661,4,[]⟩]
  | .streams => [⟨b.entry+846,4,[]⟩]

theorem setupMark (e : Loaded l a) (c : Control) (h : Active a s (beforeMarkPC c) n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) :
    ∃ t, Path engine os.profile a.b (markSetupLog a.b c) s t ∧
      BeforeMark a m n c t ∧ Scoped os.profile a.b (markSetupLog a.b c) := by
  cases c
  · let u := inst173 s
    have pc : s.rip = a.b.entry+173 := h.pc
    have step := at_inst173 e h.frame h.live pc
    simp [observe,pc] at step
    change Path engine os.profile a.b [⟨a.b.entry+173,4,[]⟩] s u at step
    have next : u.rip = a.b.entry+177 := by
      change s.rip+4 = _
      rw [pc,BitVec.add_assoc];rfl
    have arg : u.regs.rdi = a.b.packet+40 := by
      change s.regs.r14+40 = _
      rw [h.packet]
    refine ⟨u,step,⟨⟨h.frame,next,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank,arg⟩,?_⟩
    exact Scoped.cons (e.geometry.observed (d := 173) (by rw [size os];decide) (by decide) noAccess) .empty
  · let u := inst279 s
    have pc : s.rip = a.b.entry+279 := h.pc
    have step := at_inst279 e h.frame h.live pc
    simp [observe,pc] at step
    change Path engine os.profile a.b [⟨a.b.entry+279,4,[]⟩] s u at step
    have next : u.rip = a.b.entry+283 := by
      change s.rip+4 = _
      rw [pc,BitVec.add_assoc];rfl
    have arg : u.regs.rdi = a.b.packet+40 := by
      change s.regs.r14+40 = _
      rw [h.packet]
    refine ⟨u,step,⟨⟨h.frame,next,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank,arg⟩,?_⟩
    exact Scoped.cons (e.geometry.observed (d := 279) (by rw [size os];decide) (by decide) noAccess) .empty
  · let u := inst476 s
    have pc : s.rip = a.b.entry+476 := h.pc
    have step := at_inst476 e h.frame h.live pc
    simp [observe,pc] at step
    change Path engine os.profile a.b [⟨a.b.entry+476,4,[]⟩] s u at step
    have next : u.rip = a.b.entry+480 := by
      change s.rip+4 = _
      rw [pc,BitVec.add_assoc];rfl
    have arg : u.regs.rdi = a.b.packet+40 := by
      change s.regs.r14+40 = _
      rw [h.packet]
    refine ⟨u,step,⟨⟨h.frame,next,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank,arg⟩,?_⟩
    exact Scoped.cons (e.geometry.observed (d := 476) (by rw [size os];decide) (by decide) noAccess) .empty
  · let u := inst661 s
    have pc : s.rip = a.b.entry+661 := h.pc
    have step := at_inst661 e h.frame h.live pc
    simp [observe,pc] at step
    change Path engine os.profile a.b [⟨a.b.entry+661,4,[]⟩] s u at step
    have next : u.rip = a.b.entry+665 := by
      change s.rip+4 = _
      rw [pc,BitVec.add_assoc];rfl
    have arg : u.regs.rdi = a.b.packet+40 := by
      change s.regs.r14+40 = _
      rw [h.packet]
    refine ⟨u,step,⟨⟨h.frame,next,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank,arg⟩,?_⟩
    exact Scoped.cons (e.geometry.observed (d := 661) (by rw [size os];decide) (by decide) noAccess) .empty
  · let u := inst846 s
    have pc : s.rip = a.b.entry+846 := h.pc
    have step := at_inst846 e h.frame h.live pc
    simp [observe,pc] at step
    change Path engine os.profile a.b [⟨a.b.entry+846,4,[]⟩] s u at step
    have next : u.rip = a.b.entry+850 := by
      change s.rip+4 = _
      rw [pc,BitVec.add_assoc];rfl
    have arg : u.regs.rdi = a.b.packet+40 := by
      change s.regs.r14+40 = _
      rw [h.packet]
    refine ⟨u,step,⟨⟨h.frame,next,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank,arg⟩,?_⟩
    exact Scoped.cons (e.geometry.observed (d := 846) (by rw [size os];decide) (by decide) noAccess) .empty

end Quic.AppFrames.X86_64
