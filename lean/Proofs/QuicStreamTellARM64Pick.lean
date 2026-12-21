import Proofs.QuicStreamTellArguments
import Proofs.QuicStreamTellARM64PickSites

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

def pickLog (p : Profile) (b : Buffers) : NoticeSite → List Event
  | .opened => [⟨b.entry+160,4,[]⟩,
    ⟨b.entry+164,4,[(.read,cell p b 144,8)]⟩,
    ⟨b.entry+168,4,[]⟩,
    ⟨b.entry+172,4,[]⟩]
  | .data => [⟨b.entry+352,4,[]⟩,
    ⟨b.entry+356,4,[(.read,cell p b 144,8)]⟩,
    ⟨b.entry+360,4,[]⟩,
    ⟨b.entry+364,4,[]⟩]
  | .fin => [⟨b.entry+620,4,[]⟩,
    ⟨b.entry+624,4,[(.read,cell p b 144,8)]⟩,
    ⟨b.entry+628,4,[]⟩,
    ⟨b.entry+632,4,[]⟩]
  | .reset => [⟨b.entry+740,4,[]⟩,
    ⟨b.entry+744,4,[(.read,cell p b 144,8)]⟩,
    ⟨b.entry+748,4,[]⟩,
    ⟨b.entry+752,4,[]⟩]
  | .ack => [⟨b.entry+872,4,[]⟩,
    ⟨b.entry+876,4,[(.read,cell p b 144,8)]⟩,
    ⟨b.entry+880,4,[]⟩,
    ⟨b.entry+884,4,[]⟩]

theorem pickScope (e : Loaded l a) (j : NoticeSite) : Scoped os.profile a.b (pickLog os.profile a.b j) := by
  have g := e.geometry
  have rd : reads os.profile a.b (cell os.profile a.b 144) 8 := .inr (.inr (.inr
    (g.frameRead (by cases os <;> decide) (by decide))))
  cases j
  · refine Scoped.cons (g.observed (d := 160) (w := 4)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 164) (w := 4)
      (by rw [size os];decide) (by decide) (singleAccess (x := (.read,cell os.profile a.b 144,8)) rd)) ?_
    refine Scoped.cons (g.observed (d := 168) (w := 4)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 172) (w := 4)
      (by rw [size os];decide) (by decide) noAccess) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 352) (w := 4)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 356) (w := 4)
      (by rw [size os];decide) (by decide) (singleAccess (x := (.read,cell os.profile a.b 144,8)) rd)) ?_
    refine Scoped.cons (g.observed (d := 360) (w := 4)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 364) (w := 4)
      (by rw [size os];decide) (by decide) noAccess) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 620) (w := 4)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 624) (w := 4)
      (by rw [size os];decide) (by decide) (singleAccess (x := (.read,cell os.profile a.b 144,8)) rd)) ?_
    refine Scoped.cons (g.observed (d := 628) (w := 4)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 632) (w := 4)
      (by rw [size os];decide) (by decide) noAccess) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 740) (w := 4)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 744) (w := 4)
      (by rw [size os];decide) (by decide) (singleAccess (x := (.read,cell os.profile a.b 144,8)) rd)) ?_
    refine Scoped.cons (g.observed (d := 748) (w := 4)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 752) (w := 4)
      (by rw [size os];decide) (by decide) noAccess) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 872) (w := 4)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 876) (w := 4)
      (by rw [size os];decide) (by decide) (singleAccess (x := (.read,cell os.profile a.b 144,8)) rd)) ?_
    refine Scoped.cons (g.observed (d := 880) (w := 4)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 884) (w := 4)
      (by rw [size os];decide) (by decide) noAccess) ?_
    exact .empty

theorem pickRecord (e : Loaded l a) (act : Active a s (callOffset j.actionCall + 4))
    (ok : reg s 0 = 0)
    (bank : Installed os.profile a.b m (bytes s.mem)
      ((actionOut os.profile,BitVec.ofNat 64 (24+count))::slots)) :
    ∃ t, Path engine os.profile a.b (pickLog os.profile a.b j) s t ∧
      Active a t (handleStart j.handleSite) ∧
      RecordPointer j.handleSite t (actionRecord a.b count) ∧
      Installed os.profile a.b m (bytes t.mem) slots ∧
      reg t 22 = reg s 22 ∧ reg t 23 = reg s 23 ∧ reg t 24 = reg s 24 ∧
      (j = .data → reg t 21 = reg s 21) := by
  have g := e.geometry
  have saved := bank.forget (slots := slots) (fun _ h => List.mem_cons_of_mem _ h)
  have slot := bank.value _ _ List.mem_cons_self
  rw [show actionOut os.profile = 144 by cases os <;> rfl] at slot

  have loc : s.sp+144 = cell os.profile a.b 144 := by rw [act.sp];rfl
  have value : s.mem.read64 (s.sp+144) = BitVec.ofNat 64 (24+count) := by
    rw [loc,Quic.TPWrite.ARM64.read_word _ _ (g.frameFit (d := 144) (by cases os <;> decide))]
    exact slot
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    change s.sp.toNat % 16 = 0
    rw [act.sp];exact g.fp_aligned
  have access : s.mem.canRead (s.sp+144) 8 = true :=
    act.frame.read e _ _ (by rw [loc];exact .inr (.inr (.inr (g.frameRead (d := 144) (by cases os <;> decide) (by decide)))))
  have pointer : reg s 28 + s.mem.read64 (s.sp+144) = actionRecord a.b count := by
    rw [value,act.actions];rfl
  cases j
  · have p0 : s.pc = a.b.entry+160 := act.pc
    let u1 := {s with pc := s.pc+4}
    have r0 := at_inst160 (s := s) e act.frame act.live p0
    rw [inst160,if_pos ok] at r0
    change Path engine os.profile a.b [⟨a.b.entry+160,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+164 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst164 u1
    have r1 := at_inst164 (s := u1) e act.frame act.live p1 al access
    change Path engine os.profile a.b [⟨a.b.entry+164,4,[(.read,s.sp+144,8)]⟩] u1 u2 at r1
    rw [loc] at r1
    have p2 : u2.pc = a.b.entry+168 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst168 u2
    have r2 := at_inst168 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+168,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+172 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst172 u3
    have r3 := at_inst172 (s := u3) e act.frame act.live p3
    change Path engine os.profile a.b [⟨a.b.entry+172,4,[]⟩] u3 u4 at r3
    have p4 : u4.pc = a.b.entry+176 := by
      change u3.pc+4 = _
      rw [p3,BitVec.add_assoc];rfl
    exact ⟨u4,r0.append (r1.append (r2.append r3)),
      ⟨act.frame,p4,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,
      pointer,saved,rfl,rfl,rfl,by intro bad;cases bad⟩
  · have p0 : s.pc = a.b.entry+352 := act.pc
    let u1 := {s with pc := s.pc+4}
    have r0 := at_inst352 (s := s) e act.frame act.live p0
    rw [inst352,if_pos ok] at r0
    change Path engine os.profile a.b [⟨a.b.entry+352,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+356 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst356 u1
    have r1 := at_inst356 (s := u1) e act.frame act.live p1 al access
    change Path engine os.profile a.b [⟨a.b.entry+356,4,[(.read,s.sp+144,8)]⟩] u1 u2 at r1
    rw [loc] at r1
    have p2 : u2.pc = a.b.entry+360 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst360 u2
    have r2 := at_inst360 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+360,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+364 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst364 u3
    have r3 := at_inst364 (s := u3) e act.frame act.live p3
    change Path engine os.profile a.b [⟨a.b.entry+364,4,[]⟩] u3 u4 at r3
    have p4 : u4.pc = a.b.entry+368 := by
      change u3.pc+4 = _
      rw [p3,BitVec.add_assoc];rfl
    exact ⟨u4,r0.append (r1.append (r2.append r3)),
      ⟨act.frame,p4,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,
      pointer,saved,rfl,rfl,rfl,fun _ => rfl⟩
  · have p0 : s.pc = a.b.entry+620 := act.pc
    let u1 := {s with pc := s.pc+4}
    have r0 := at_inst620 (s := s) e act.frame act.live p0
    rw [inst620,if_pos ok] at r0
    change Path engine os.profile a.b [⟨a.b.entry+620,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+624 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst624 u1
    have r1 := at_inst624 (s := u1) e act.frame act.live p1 al access
    change Path engine os.profile a.b [⟨a.b.entry+624,4,[(.read,s.sp+144,8)]⟩] u1 u2 at r1
    rw [loc] at r1
    have p2 : u2.pc = a.b.entry+628 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst628 u2
    have r2 := at_inst628 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+628,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+632 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst632 u3
    have r3 := at_inst632 (s := u3) e act.frame act.live p3
    change Path engine os.profile a.b [⟨a.b.entry+632,4,[]⟩] u3 u4 at r3
    have p4 : u4.pc = a.b.entry+636 := by
      change u3.pc+4 = _
      rw [p3,BitVec.add_assoc];rfl
    exact ⟨u4,r0.append (r1.append (r2.append r3)),
      ⟨act.frame,p4,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,
      pointer,saved,rfl,rfl,rfl,by intro bad;cases bad⟩
  · have p0 : s.pc = a.b.entry+740 := act.pc
    let u1 := {s with pc := s.pc+4}
    have r0 := at_inst740 (s := s) e act.frame act.live p0
    rw [inst740,if_pos ok] at r0
    change Path engine os.profile a.b [⟨a.b.entry+740,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+744 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst744 u1
    have r1 := at_inst744 (s := u1) e act.frame act.live p1 al access
    change Path engine os.profile a.b [⟨a.b.entry+744,4,[(.read,s.sp+144,8)]⟩] u1 u2 at r1
    rw [loc] at r1
    have p2 : u2.pc = a.b.entry+748 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst748 u2
    have r2 := at_inst748 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+748,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+752 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst752 u3
    have r3 := at_inst752 (s := u3) e act.frame act.live p3
    change Path engine os.profile a.b [⟨a.b.entry+752,4,[]⟩] u3 u4 at r3
    have p4 : u4.pc = a.b.entry+756 := by
      change u3.pc+4 = _
      rw [p3,BitVec.add_assoc];rfl
    exact ⟨u4,r0.append (r1.append (r2.append r3)),
      ⟨act.frame,p4,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,
      pointer,saved,rfl,rfl,rfl,by intro bad;cases bad⟩
  · have p0 : s.pc = a.b.entry+872 := act.pc
    let u1 := {s with pc := s.pc+4}
    have r0 := at_inst872 (s := s) e act.frame act.live p0
    rw [inst872,if_pos ok] at r0
    change Path engine os.profile a.b [⟨a.b.entry+872,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+876 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst876 u1
    have r1 := at_inst876 (s := u1) e act.frame act.live p1 al access
    change Path engine os.profile a.b [⟨a.b.entry+876,4,[(.read,s.sp+144,8)]⟩] u1 u2 at r1
    rw [loc] at r1
    have p2 : u2.pc = a.b.entry+880 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst880 u2
    have r2 := at_inst880 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+880,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+884 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst884 u3
    have r3 := at_inst884 (s := u3) e act.frame act.live p3
    change Path engine os.profile a.b [⟨a.b.entry+884,4,[]⟩] u3 u4 at r3
    have p4 : u4.pc = a.b.entry+888 := by
      change u3.pc+4 = _
      rw [p3,BitVec.add_assoc];rfl
    exact ⟨u4,r0.append (r1.append (r2.append r3)),
      ⟨act.frame,p4,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,
      pointer,saved,rfl,rfl,rfl,by intro bad;cases bad⟩

end Quic.StreamTell.ARM64
