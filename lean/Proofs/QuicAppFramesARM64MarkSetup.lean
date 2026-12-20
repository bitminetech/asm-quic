import Proofs.QuicAppFramesMark
import Expected.QuicAppFramesARM64MarkCall
import Proofs.QuicAppFramesARM64MarkSites

namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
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

def beforeMarkPC : Control → Nat
  | .done => 180
  | .response => 280
  | .retire => 436
  | .data => 596
  | .streams => 756

def markSetupLog (b : Buffers) : Control → List Event
  | .done => [⟨b.entry+180,4,[]⟩]
  | .response => [⟨b.entry+280,4,[]⟩]
  | .retire => [⟨b.entry+436,4,[]⟩]
  | .data => [⟨b.entry+596,4,[]⟩]
  | .streams => [⟨b.entry+756,4,[]⟩]

theorem setupMark (e : Loaded l a) (c : Control) (h : Active a s (beforeMarkPC c) n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) :
    ∃ t, Path engine os.profile a.b (markSetupLog a.b c) s t ∧
      BeforeMark a m n c t ∧ Scoped os.profile a.b (markSetupLog a.b c) := by
  cases c
  · let u := inst180 s
    have pc : s.pc = a.b.entry+180 := h.pc
    have step := at_inst180 e h.frame h.live pc
    change Path engine os.profile a.b [⟨a.b.entry+180,4,[]⟩] s u at step
    have next : u.pc = a.b.entry+184 := by
      change s.pc+4 = _
      rw [pc,BitVec.add_assoc];rfl
    have arg : reg u 0 = a.b.packet+40 := by
      change reg s 23+40 = _
      rw [h.packet]
    refine ⟨u,step,⟨⟨h.frame,next,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,bank,arg⟩,?_⟩
    exact Scoped.cons (e.geometry.observed (d := 180) (by rw [size os];decide) (by decide) noAccess) .empty
  · let u := inst280 s
    have pc : s.pc = a.b.entry+280 := h.pc
    have step := at_inst280 e h.frame h.live pc
    change Path engine os.profile a.b [⟨a.b.entry+280,4,[]⟩] s u at step
    have next : u.pc = a.b.entry+284 := by
      change s.pc+4 = _
      rw [pc,BitVec.add_assoc];rfl
    have arg : reg u 0 = a.b.packet+40 := by
      change reg s 23+40 = _
      rw [h.packet]
    refine ⟨u,step,⟨⟨h.frame,next,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,bank,arg⟩,?_⟩
    exact Scoped.cons (e.geometry.observed (d := 280) (by rw [size os];decide) (by decide) noAccess) .empty
  · let u := inst436 s
    have pc : s.pc = a.b.entry+436 := h.pc
    have step := at_inst436 e h.frame h.live pc
    change Path engine os.profile a.b [⟨a.b.entry+436,4,[]⟩] s u at step
    have next : u.pc = a.b.entry+440 := by
      change s.pc+4 = _
      rw [pc,BitVec.add_assoc];rfl
    have arg : reg u 0 = a.b.packet+40 := by
      change reg s 23+40 = _
      rw [h.packet]
    refine ⟨u,step,⟨⟨h.frame,next,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,bank,arg⟩,?_⟩
    exact Scoped.cons (e.geometry.observed (d := 436) (by rw [size os];decide) (by decide) noAccess) .empty
  · let u := inst596 s
    have pc : s.pc = a.b.entry+596 := h.pc
    have step := at_inst596 e h.frame h.live pc
    change Path engine os.profile a.b [⟨a.b.entry+596,4,[]⟩] s u at step
    have next : u.pc = a.b.entry+600 := by
      change s.pc+4 = _
      rw [pc,BitVec.add_assoc];rfl
    have arg : reg u 0 = a.b.packet+40 := by
      change reg s 23+40 = _
      rw [h.packet]
    refine ⟨u,step,⟨⟨h.frame,next,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,bank,arg⟩,?_⟩
    exact Scoped.cons (e.geometry.observed (d := 596) (by rw [size os];decide) (by decide) noAccess) .empty
  · let u := inst756 s
    have pc : s.pc = a.b.entry+756 := h.pc
    have step := at_inst756 e h.frame h.live pc
    change Path engine os.profile a.b [⟨a.b.entry+756,4,[]⟩] s u at step
    have next : u.pc = a.b.entry+760 := by
      change s.pc+4 = _
      rw [pc,BitVec.add_assoc];rfl
    have arg : reg u 0 = a.b.packet+40 := by
      change reg s 23+40 = _
      rw [h.packet]
    refine ⟨u,step,⟨⟨h.frame,next,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,bank,arg⟩,?_⟩
    exact Scoped.cons (e.geometry.observed (d := 756) (by rw [size os];decide) (by decide) noAccess) .empty

end Quic.AppFrames.ARM64
