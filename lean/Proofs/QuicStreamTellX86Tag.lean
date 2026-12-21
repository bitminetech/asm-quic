import Proofs.QuicStreamTellArguments
import Proofs.QuicStreamTellX86PublishAction

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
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
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {kind : Address} {count n : Nat}

def tagPC : NoticeSite → Nat
  | .opened => 106
  | .data => 323
  | .fin => 590
  | .reset => 715
  | .ack => 866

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
  | .opened => [⟨b.entry+106,5,[]⟩,
    ⟨b.entry+111,5,[]⟩]
  | .data => [⟨b.entry+323,5,[]⟩]
  | .fin => [⟨b.entry+590,5,[]⟩,
    ⟨b.entry+595,5,[]⟩]
  | .reset => [⟨b.entry+715,5,[]⟩,
    ⟨b.entry+720,5,[]⟩]
  | .ack => [⟨b.entry+866,5,[]⟩,
    ⟨b.entry+871,5,[]⟩]

theorem tagScope (e : Loaded l a) (j : NoticeSite) : Scoped os.profile a.b (tagLog a.b j) := by
  have g := e.geometry
  cases j
  · refine Scoped.cons (g.observed (d := 106) (w := 5)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 111) (w := 5)
      (by rw [size os];decide) (by decide) noAccess) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 323) (w := 5)
      (by rw [size os];decide) (by decide) noAccess) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 590) (w := 5)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 595) (w := 5)
      (by rw [size os];decide) (by decide) noAccess) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 715) (w := 5)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 720) (w := 5)
      (by rw [size os];decide) (by decide) noAccess) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 866) (w := 5)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 871) (w := 5)
      (by rw [size os];decide) (by decide) noAccess) ?_
    exact .empty

theorem loadTag (e : Loaded l a) (act : Active a s (tagPC j))
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (length : if j.index.val = 1 then s.regs.rsi = (BitVec.ofNat 64 n) else n = tagSize j) :
    ∃ t, Path engine os.profile a.b (tagLog a.b j) s t ∧ Active a t (fillStart j) ∧
      Installed os.profile a.b m (bytes t.mem) slots ∧
      t.regs.rdi = (tagWord j) ∧
      t.regs.rsi = (BitVec.ofNat 64 n) ∧
      t.regs.r12 = s.regs.r12 ∧
      t.regs.r13 = s.regs.r13 := by
  cases j
  · change n = 40 at length
    subst n
    have p0 : s.rip = a.b.entry+106 := act.pc
    let u1 := inst106 s
    have r0 := at_inst106 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨s.rip,5,[]⟩] s u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+111 := by
      change s.rip+5 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst111 u1
    have r1 := at_inst111 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨u1.rip,5,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+116 := by
      change u1.rip+5 = _
      rw [p1,BitVec.add_assoc];rfl
    exact ⟨u2,r0.append r1,⟨act.frame,p2,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.live,act.direction,act.ambient⟩,bank,rfl,rfl,rfl,rfl⟩
  · change s.regs.rsi = (BitVec.ofNat 64 n) at length
    have p0 : s.rip = a.b.entry+323 := act.pc
    let u1 := inst323 s
    have r0 := at_inst323 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨s.rip,5,[]⟩] s u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+328 := by
      change s.rip+5 = _
      rw [p0,BitVec.add_assoc];rfl
    exact ⟨u1,r0,⟨act.frame,p1,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.live,act.direction,act.ambient⟩,bank,rfl,length,rfl,rfl⟩
  · change n = 24 at length
    subst n
    have p0 : s.rip = a.b.entry+590 := act.pc
    let u1 := inst590 s
    have r0 := at_inst590 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨s.rip,5,[]⟩] s u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+595 := by
      change s.rip+5 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst595 u1
    have r1 := at_inst595 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨u1.rip,5,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+600 := by
      change u1.rip+5 = _
      rw [p1,BitVec.add_assoc];rfl
    exact ⟨u2,r0.append r1,⟨act.frame,p2,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.live,act.direction,act.ambient⟩,bank,rfl,rfl,rfl,rfl⟩
  · change n = 32 at length
    subst n
    have p0 : s.rip = a.b.entry+715 := act.pc
    let u1 := inst715 s
    have r0 := at_inst715 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨s.rip,5,[]⟩] s u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+720 := by
      change s.rip+5 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst720 u1
    have r1 := at_inst720 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨u1.rip,5,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+725 := by
      change u1.rip+5 = _
      rw [p1,BitVec.add_assoc];rfl
    exact ⟨u2,r0.append r1,⟨act.frame,p2,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.live,act.direction,act.ambient⟩,bank,rfl,rfl,rfl,rfl⟩
  · change n = 32 at length
    subst n
    have p0 : s.rip = a.b.entry+866 := act.pc
    let u1 := inst866 s
    have r0 := at_inst866 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨s.rip,5,[]⟩] s u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+871 := by
      change s.rip+5 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst871 u1
    have r1 := at_inst871 (s := u1) e act.frame act.live p1
    change Path engine os.profile a.b [⟨u1.rip,5,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+876 := by
      change u1.rip+5 = _
      rw [p1,BitVec.add_assoc];rfl
    exact ⟨u2,r0.append r1,⟨act.frame,p2,act.sp,act.arena,act.actions,act.stream,act.connection,
      act.live,act.direction,act.ambient⟩,bank,rfl,rfl,rfl,rfl⟩

end Quic.StreamTell.X86_64
