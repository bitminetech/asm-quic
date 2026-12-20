import Proofs.QuicStreamOutMark
import Expected.QuicStreamOutARM64MarkCall
import Proofs.QuicStreamOutARM64MarkSites

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {m : Bytes} {n : Nat}

structure BeforeMark (a : Invocation os) (m : Bytes) (n : Nat)
    (c : Control) (s : Arm64.State) : Prop where
  active : Active a s (callOffset (markCall c)) n
  bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)
  flags : reg s 0 = a.b.packet+40

def markSetupLog (b : Buffers) : Control → List Event
  | .reset => [⟨b.entry+368,4,[]⟩]
  | .stop => [⟨b.entry+584,4,[]⟩]
  | .credit => [⟨b.entry+796,4,[]⟩]

theorem setupMark (e : Loaded l a) (c : Control) (h : Active a s (afterRecord c) n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) :
    ∃ t, Path engine os.profile a.b (markSetupLog a.b c) s t ∧
      BeforeMark a m n c t ∧ Scoped os.profile a.b (markSetupLog a.b c) := by
  cases c
  · let u := inst368 s
    have pc : s.pc = a.b.entry+368 := h.pc
    have step := at_inst368 e h.frame h.live pc
    change Path engine os.profile a.b [⟨a.b.entry+368,4,[]⟩] s u at step
    have next : u.pc = a.b.entry+372 := by
      change s.pc+4 = _
      rw [pc,BitVec.add_assoc];rfl
    have arg : reg u 0 = a.b.packet+40 := by
      change reg s 23+40 = _
      rw [h.packet]
    refine ⟨u,step,⟨⟨h.frame,next,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,bank,arg⟩,?_⟩
    exact Scoped.cons (e.geometry.observed (d := 368) (by rw [size os];decide) (by decide) noAccess) .empty
  · let u := inst584 s
    have pc : s.pc = a.b.entry+584 := h.pc
    have step := at_inst584 e h.frame h.live pc
    change Path engine os.profile a.b [⟨a.b.entry+584,4,[]⟩] s u at step
    have next : u.pc = a.b.entry+588 := by
      change s.pc+4 = _
      rw [pc,BitVec.add_assoc];rfl
    have arg : reg u 0 = a.b.packet+40 := by
      change reg s 23+40 = _
      rw [h.packet]
    refine ⟨u,step,⟨⟨h.frame,next,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,bank,arg⟩,?_⟩
    exact Scoped.cons (e.geometry.observed (d := 584) (by rw [size os];decide) (by decide) noAccess) .empty
  · let u := inst796 s
    have pc : s.pc = a.b.entry+796 := h.pc
    have step := at_inst796 e h.frame h.live pc
    change Path engine os.profile a.b [⟨a.b.entry+796,4,[]⟩] s u at step
    have next : u.pc = a.b.entry+800 := by
      change s.pc+4 = _
      rw [pc,BitVec.add_assoc];rfl
    have arg : reg u 0 = a.b.packet+40 := by
      change reg s 23+40 = _
      rw [h.packet]
    refine ⟨u,step,⟨⟨h.frame,next,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,bank,arg⟩,?_⟩
    exact Scoped.cons (e.geometry.observed (d := 796) (by rw [size os];decide) (by decide) noAccess) .empty

end Quic.StreamOut.ARM64
