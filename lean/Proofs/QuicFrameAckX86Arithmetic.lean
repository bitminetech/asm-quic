import Proofs.QuicFrameAckScaleValue
import Proofs.QuicFrameAckX86ShiftOps
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckX86DelaySites
import Proofs.QuicFrameAckX86Prologue

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def arithmeticLog (b : Buffers) : List Event :=
  [⟨b.entry+186,3,[]⟩,
   ⟨b.entry+189,3,[]⟩,
   ⟨b.entry+192,3,[]⟩,
   ⟨b.entry+195,3,[]⟩,
   ⟨b.entry+198,3,[]⟩,
   ⟨b.entry+201,7,[]⟩,
   ⟨b.entry+208,4,[]⟩]

theorem arithmeticScope (e : Loaded l a) : Scoped os.profile a.b (arithmeticLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 186)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 189)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 192)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 195)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 198)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 201)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 208)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem arithmetic (e : Loaded l a) {u0 : Cpu} {q : Input} {raw ex : Address}
    (act : Active a q u0 186) (cap : ex.toNat ≤ 20)
    (value : u0.regs.rax = raw) (shift : u0.regs.rcx = ex) :
    ∃ t, Path engine os.profile a.b (arithmeticLog a.b) u0 t ∧ Active a q t 212 ∧
      t.mem = u0.mem ∧ t.regs.rbp = u0.regs.rbp ∧ t.regs.r12 = u0.regs.r12 ∧
      t.regs.rax = scaled raw ex := by
  have p0 := act.pc
  have r0 := at_inst186 (s := u0) e act.frame act.live p0
  let u1 := inst186 u0
  change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+189 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst189 (s := u1) e act.frame act.live p1
  let u2 := inst189 u1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+192 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have input2 : Active a q u1 189 :=
    ⟨act.frame,p1,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩
  have ct2 := amount (s := u1) shift cap
  have data2 := shlKeeps input2 ex.toNat
  rw [← ct2] at data2
  change Active a q u2 192 ∧ u2.mem = u1.mem ∧ u2.regs.rbp = u1.regs.rbp ∧
      u2.regs.r12 = u1.regs.r12 ∧ u2.regs.r8 = u1.regs.r8 ∧
      u2.regs.rcx = u1.regs.rcx ∧ u2.regs.rax =
        u1.regs.rax <<< (Flags.shiftCount .q ((u1.getReg .b .rcx).setWidth 8)) at data2
  obtain ⟨a2,m2,bp2,end2,raw2,cx2,left⟩ := data2
  rw [ct2] at left
  have r2 := at_inst192 (s := u2) e a2.frame a2.live p2
  let u3 := inst192 u2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+195 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst195 (s := u3) e a2.frame a2.live p3
  let u4 := inst195 u3
  change Path engine os.profile a.b [⟨u3.rip,3,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+198 := by
    change u3.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  have input4 : Active a q u3 195 :=
    ⟨a2.frame,p3,a2.sp,a2.arena,a2.work,a2.space,a2.connection,a2.live,a2.direction,a2.ambient⟩
  have ct4 := amount (s := u3) (cx2.trans shift) cap
  have data4 := shrKeeps input4 ex.toNat
  rw [← ct4] at data4
  change Active a q u4 198 ∧ u4.mem = u3.mem ∧ u4.regs.rbp = u3.regs.rbp ∧
      u4.regs.r12 = u3.regs.r12 ∧ u4.regs.r8 = u3.regs.r8 ∧
      u4.regs.rax = u3.regs.rax ∧ u4.regs.r9 =
        u3.regs.r9 >>> (Flags.shiftCount .q ((u3.getReg .b .rcx).setWidth 8)) at data4
  obtain ⟨a4,m4,bp4,end4,raw4,ax4,right⟩ := data4
  rw [ct4] at right
  have r4 := at_inst198 (s := u4) e a4.frame a4.live p4
  let u5 := inst198 u4
  change Path engine os.profile a.b [⟨u4.rip,3,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have p5 : u5.rip = a.b.entry+201 := by
    change u4.rip+3 = _
    rw [p4,BitVec.add_assoc];rfl
  have r5 := at_inst201 (s := u5) e a4.frame a4.live p5
  let u6 := inst201 u5
  change Path engine os.profile a.b [⟨u5.rip,7,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have p6 : u6.rip = a.b.entry+208 := by
    change u5.rip+7 = _
    rw [p5,BitVec.add_assoc];rfl
  have r6 := at_inst208 (s := u6) e a4.frame a4.live p6
  let u7 := inst208 u6
  change Path engine os.profile a.b [⟨u6.rip,4,[]⟩] u6 u7 at r6
  rw [p6] at r6
  have p7 : u7.rip = a.b.entry+212 := by
    change u6.rip+4 = _
    rw [p6,BitVec.add_assoc];rfl
  have shifted : u2.regs.rax = raw <<< ex.toNat := by
    rw [left];exact congrArg (fun y : Address => y <<< ex.toNat) value
  have orig : u4.regs.r8 = raw := raw4.trans (raw2.trans value)
  have rev : u4.regs.r9 = raw <<< ex.toNat >>> ex.toNat := by
    rw [right];exact congrArg (fun y : Address => y >>> ex.toNat) shifted
  have retained : u4.regs.rax = raw <<< ex.toNat := ax4.trans shifted
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),
    ⟨a4.frame,p7,a4.sp,a4.arena,a4.work,a4.space,a4.connection,a4.live,a4.direction,a4.ambient⟩,
    m4.trans m2,bp4.trans bp2,end4.trans end2,?_⟩
  change (if Cc.ne.eval (Flags.sub .q u4.regs.r9 u4.regs.r8 u4.flags)
    then (-1 : Address) else u4.regs.rax) = _
  rw [different,orig,rev,retained,← scaleValue raw ex cap]
  simp [ite_not]

end Quic.FrameAck.X86_64
