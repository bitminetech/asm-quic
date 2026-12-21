import Proofs.QuicStreamTellArguments
import Proofs.QuicStreamTellARM64PublishAction

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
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
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {kind : Address} {count n : Nat}

def tagPC : NoticeSite → Nat
  | .opened => 128
  | .data => 324
  | .fin => 588
  | .reset => 708
  | .ack => 840

def tagWord : NoticeSite → Address
  | .opened => 6
  | .data => 7
  | .fin => 8
  | .reset => 9
  | .ack => 10

def tagSize : NoticeSite → Nat
  | .opened => 40
  | .data => 0
  | .fin => 24
  | .reset => 32
  | .ack => 32

def tagLog (b : Buffers) : NoticeSite → List Event
  | .opened => [⟨b.entry+128,4,[]⟩,
    ⟨b.entry+132,4,[]⟩]
  | .data => [⟨b.entry+324,4,[]⟩]
  | .fin => [⟨b.entry+588,4,[]⟩,
    ⟨b.entry+592,4,[]⟩]
  | .reset => [⟨b.entry+708,4,[]⟩,
    ⟨b.entry+712,4,[]⟩]
  | .ack => [⟨b.entry+840,4,[]⟩,
    ⟨b.entry+844,4,[]⟩]

theorem tagScope (e : Loaded l a) (j : NoticeSite) : Scoped os.profile a.b (tagLog a.b j) := by
  have g := e.geometry
  cases j
  · refine Scoped.cons (g.observed (d := 128) (w := 4)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 132) (w := 4)
      (by rw [size os];decide) (by decide) noAccess) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 324) (w := 4)
      (by rw [size os];decide) (by decide) noAccess) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 588) (w := 4)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 592) (w := 4)
      (by rw [size os];decide) (by decide) noAccess) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 708) (w := 4)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 712) (w := 4)
      (by rw [size os];decide) (by decide) noAccess) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 840) (w := 4)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 844) (w := 4)
      (by rw [size os];decide) (by decide) noAccess) ?_
    exact .empty

theorem loadTag (e : Loaded l a) (act : Active a s (tagPC j))
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (length : if j.index.val = 1 then reg s 1 = (BitVec.ofNat 64 n) else n = tagSize j) :
    ∃ t, Path engine os.profile a.b (tagLog a.b j) s t ∧ Active a t (fillStart j) ∧
      Installed os.profile a.b m (bytes t.mem) slots ∧
      reg t 0 = (tagWord j) ∧
      reg t 1 = (BitVec.ofNat 64 n) ∧
      reg t 21 = reg s 21 ∧
      reg t 22 = reg s 22 ∧
      reg t 23 = reg s 23 ∧
      reg t 24 = reg s 24 ∧
      reg t 25 = reg s 25 := by
  cases j
  · change n = 40 at length
    subst n
    have p0 : s.pc = a.b.entry+128 := act.pc
    let u1 := inst128 s
    have r0 := at_inst128 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨a.b.entry+128,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+132 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst132 u1
    have r1 := at_inst132 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨a.b.entry+132,4,[]⟩] u1 u2 at r1
    have p2 : u2.pc = a.b.entry+136 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    exact ⟨u2,r0.append r1,⟨act.frame,p2,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.freed,act.live,act.vectors,act.platform⟩,bank,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · change reg s 1 = (BitVec.ofNat 64 n) at length
    have p0 : s.pc = a.b.entry+324 := act.pc
    let u1 := inst324 s
    have r0 := at_inst324 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨a.b.entry+324,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+328 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    exact ⟨u1,r0,⟨act.frame,p1,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.freed,act.live,act.vectors,act.platform⟩,bank,rfl,length,rfl,rfl,rfl,rfl,rfl⟩
  · change n = 24 at length
    subst n
    have p0 : s.pc = a.b.entry+588 := act.pc
    let u1 := inst588 s
    have r0 := at_inst588 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨a.b.entry+588,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+592 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst592 u1
    have r1 := at_inst592 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨a.b.entry+592,4,[]⟩] u1 u2 at r1
    have p2 : u2.pc = a.b.entry+596 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    exact ⟨u2,r0.append r1,⟨act.frame,p2,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.freed,act.live,act.vectors,act.platform⟩,bank,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · change n = 32 at length
    subst n
    have p0 : s.pc = a.b.entry+708 := act.pc
    let u1 := inst708 s
    have r0 := at_inst708 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨a.b.entry+708,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+712 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst712 u1
    have r1 := at_inst712 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨a.b.entry+712,4,[]⟩] u1 u2 at r1
    have p2 : u2.pc = a.b.entry+716 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    exact ⟨u2,r0.append r1,⟨act.frame,p2,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.freed,act.live,act.vectors,act.platform⟩,bank,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · change n = 32 at length
    subst n
    have p0 : s.pc = a.b.entry+840 := act.pc
    let u1 := inst840 s
    have r0 := at_inst840 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨a.b.entry+840,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+844 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst844 u1
    have r1 := at_inst844 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨a.b.entry+844,4,[]⟩] u1 u2 at r1
    have p2 : u2.pc = a.b.entry+848 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    exact ⟨u2,r0.append r1,⟨act.frame,p2,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.freed,act.live,act.vectors,act.platform⟩,bank,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Quic.StreamTell.ARM64
