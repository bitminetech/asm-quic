import Proofs.QuicStreamOutMark
import Expected.QuicStreamOutX86MarkCall
import Proofs.QuicStreamOutX86MarkSites

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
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

def markSetupLog (b : Buffers) : Control → List Event
  | .reset => [⟨b.entry+395,4,[]⟩]
  | .stop => [⟨b.entry+631,4,[]⟩]
  | .credit => [⟨b.entry+876,4,[]⟩]

theorem setupMark (e : Loaded l a) (c : Control) (h : Active a s (afterRecord c) n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) :
    ∃ t, Path engine os.profile a.b (markSetupLog a.b c) s t ∧
      BeforeMark a m n c t ∧ Scoped os.profile a.b (markSetupLog a.b c) := by
  cases c
  · let u := inst395 s
    have pc : s.rip = a.b.entry+395 := h.pc
    have step := at_inst395 e h.frame h.live pc
    simp [observe,pc] at step
    change Path engine os.profile a.b [⟨a.b.entry+395,4,[]⟩] s u at step
    have next : u.rip = a.b.entry+399 := by
      change s.rip+4 = _
      rw [pc,BitVec.add_assoc];rfl
    have arg : u.regs.rdi = a.b.packet+40 := by
      change s.regs.r14+40 = _
      rw [h.packet]
    refine ⟨u,step,⟨⟨h.frame,next,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank,arg⟩,?_⟩
    exact Scoped.cons (e.geometry.observed (d := 395) (by rw [size os];decide) (by decide) noAccess) .empty
  · let u := inst631 s
    have pc : s.rip = a.b.entry+631 := h.pc
    have step := at_inst631 e h.frame h.live pc
    simp [observe,pc] at step
    change Path engine os.profile a.b [⟨a.b.entry+631,4,[]⟩] s u at step
    have next : u.rip = a.b.entry+635 := by
      change s.rip+4 = _
      rw [pc,BitVec.add_assoc];rfl
    have arg : u.regs.rdi = a.b.packet+40 := by
      change s.regs.r14+40 = _
      rw [h.packet]
    refine ⟨u,step,⟨⟨h.frame,next,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank,arg⟩,?_⟩
    exact Scoped.cons (e.geometry.observed (d := 631) (by rw [size os];decide) (by decide) noAccess) .empty
  · let u := inst876 s
    have pc : s.rip = a.b.entry+876 := h.pc
    have step := at_inst876 e h.frame h.live pc
    simp [observe,pc] at step
    change Path engine os.profile a.b [⟨a.b.entry+876,4,[]⟩] s u at step
    have next : u.rip = a.b.entry+880 := by
      change s.rip+4 = _
      rw [pc,BitVec.add_assoc];rfl
    have arg : u.regs.rdi = a.b.packet+40 := by
      change s.regs.r14+40 = _
      rw [h.packet]
    refine ⟨u,step,⟨⟨h.frame,next,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank,arg⟩,?_⟩
    exact Scoped.cons (e.geometry.observed (d := 876) (by rw [size os];decide) (by decide) noAccess) .empty

end Quic.StreamOut.X86_64
