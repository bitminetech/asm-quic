import Proofs.QuicFramesOutX86PendingSites
import Proofs.QuicFramesOutX86CloseEnd
import Proofs.QuicFramesOutX86Invoke

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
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

variable {n : Nat}

def pendingSetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+128,3,[]⟩,
   ⟨b.entry+131,3,[]⟩,
   ⟨b.entry+134,5,[(.write,cell p b 32,8)]⟩,
   ⟨b.entry+139,9,[(.write,cell p b 40,8)]⟩,
   ⟨b.entry+148,3,[]⟩,
   ⟨b.entry+151,5,[]⟩,
   ⟨b.entry+156,5,[]⟩,
   ⟨b.entry+161,5,[]⟩]

theorem pendingSetupScope (e : Loaded l a) : Scoped os.profile a.b (pendingSetupLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 128)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 131)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 134)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 32,8)) (g.cellWrite (i := 32) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 139)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 40,8)) (g.cellWrite (i := 40) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 148)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 151)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 156)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 161)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem pendingSetup (e : Loaded l a) (h : Active a s 128 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)) :
    ∃ t, Path engine os.profile a.b (pendingSetupLog os.profile a.b) s t ∧
      Active a t 166 n ∧
      Installed os.profile a.b m (bytes t.mem) (pendingSlots os.profile a.b (dataSlots a)) ∧
      t.regs.rdi = a.b.arena ∧
      t.regs.rsi = (scratchAt os.profile a.b 0) ∧
      t.regs.rdx = (scratchAt os.profile a.b 8) ∧
      t.regs.rcx = (scratchAt os.profile a.b 16) := by
  have g := e.geometry
  have delta : a.b.connection - a.b.arena = BitVec.ofNat 64 a.b.connOffset := by
    rw [Buffers.connection,BitVec.add_comm,BitVec.add_sub_cancel]
  have p0 : s.rip = a.b.entry+128 := h.pc
  have wr0 := g.cellWrite (i := 32) (by cases os <;> decide)
  have wr1 := g.cellWrite (i := 40) (by cases os <;> decide)
  let u1 := inst128 s
  have r0 := at_inst128 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+131 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst131 u1
  have r1 := at_inst131 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+134 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst134 u2
  have loc0 : u2.regs.rsp+32 = cell os.profile a.b 32 := by
    change s.regs.rsp+32 = _
    rw [h.sp];rfl
  have value : u2.regs.rsi = BitVec.ofNat 64 a.b.connOffset := by
    change s.regs.rbx - s.regs.r15 = _
    rw [h.connection,h.arena,delta]
  have r2 := at_inst134 (s := u2) e h.frame h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,5,[(.write,u2.regs.rsp+32,8)]⟩] u2 u3 at r2
  rw [p2,loc0] at r2
  obtain ⟨fr0,mem0⟩ := store_at e h.frame (t := u3) (w := BitVec.ofNat 64 a.b.connOffset) wr0
    (by rw [← loc0,← value] <;> rfl)
  have bank0 := bank.push (i := 32) (w := BitVec.ofNat 64 a.b.connOffset) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem0
  have p3 : u3.rip = a.b.entry+139 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst139 u3
  have loc1 : u3.regs.rsp+40 = cell os.profile a.b 40 := by
    change s.regs.rsp+40 = _
    rw [h.sp];rfl
  have r3 := at_inst139 (s := u3) e fr0 h.live p3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,9,[(.write,u3.regs.rsp+40,8)]⟩] u3 u4 at r3
  rw [p3,loc1] at r3
  obtain ⟨fr1,mem1⟩ := store_at e fr0 (t := u4) (w := 0) wr1
    (by rw [← loc1] <;> rfl)
  have bank1 := bank0.push (i := 40) (w := 0) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem1
  have p4 : u4.rip = a.b.entry+148 := by
    change u3.rip+9 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst148 u4
  have r4 := at_inst148 (s := u4) e fr1 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,3,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have p5 : u5.rip = a.b.entry+151 := by
    change u4.rip+3 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst151 u5
  have r5 := at_inst151 (s := u5) e fr1 h.live p5
  change Path engine os.profile a.b [⟨u5.rip,5,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have p6 : u6.rip = a.b.entry+156 := by
    change u5.rip+5 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst156 u6
  have r6 := at_inst156 (s := u6) e fr1 h.live p6
  change Path engine os.profile a.b [⟨u6.rip,5,[]⟩] u6 u7 at r6
  rw [p6] at r6
  have p7 : u7.rip = a.b.entry+161 := by
    change u6.rip+5 = _
    rw [p6,BitVec.add_assoc];rfl
  let u8 := inst161 u7
  have r7 := at_inst161 (s := u7) e fr1 h.live p7
  change Path engine os.profile a.b [⟨u7.rip,5,[]⟩] u7 u8 at r7
  rw [p7] at r7
  have p8 : u8.rip = a.b.entry+166 := by
    change u7.rip+5 = _
    rw [p7,BitVec.add_assoc];rfl
  refine ⟨u8,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7))))))),
    ⟨fr1,p8,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,?_,h.arena,?_,?_,?_⟩
  · cases os <;> exact bank1
  · change s.regs.rsp+32 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp+40 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp+48 = _
    rw [h.sp];cases os <;> rfl

end Quic.FramesOut.X86_64
