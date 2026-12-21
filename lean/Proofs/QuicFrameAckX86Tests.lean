import Proofs.QuicFrameAckX86Stage
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckX86FirstSites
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

def firstStatusLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+300,5,[(.read,cell os.profile b 64,8)]⟩,
   ⟨b.entry+305,5,[(.read,cell os.profile b 72,8)]⟩,
   ⟨b.entry+310,3,[]⟩,
   ⟨b.entry+313,2,[]⟩]

theorem firstStatusScope (e : Loaded l a) : Scoped os.profile a.b (firstStatusLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 300)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 64,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 64) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 305)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 72,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 72) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 310)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 313)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem firstStatus (e : Loaded l a) {q : Input} {u0 : Cpu} {value : Address}
    (act : Active a q u0 300) (code : some u0.regs.rax = some value) :
    ∃ t, Path engine os.profile a.b (firstStatusLog os a.b) u0 t ∧
      Active a q t (if value = 0 then 315 else 330) ∧ bytes t.mem = bytes u0.mem ∧
      t.regs.rdi = wordAt (bytes u0.mem) (cell os.profile a.b 64) ∧
      t.regs.rbp = u0.regs.rbp ∧
      t.regs.r12 = u0.regs.r12 := by
  have v := Option.some.inj code
  have p0 := act.pc
  let u1 := inst300 u0
  have r0 := at_inst300 (s := u0) e act.frame act.live p0
  have loc0 : u0.regs.rsp+64 = cell os.profile a.b 64 := congrArg (fun x : Address => x+64) act.sp
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.read,u0.regs.rsp+64,8)]⟩] u0 u1 at r0
  rw [p0,loc0] at r0
  have src : u0.mem.readSize .q (u0.regs.rsp+64) = wordAt (bytes u0.mem) (cell os.profile a.b 64) := by
    rw [loc0,read_word _ _ (e.geometry.frameFit (d := 64) (by cases os <;> decide))]
  have p1 : u1.rip = a.b.entry+305 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst305 u1
  have r1 := at_inst305 (s := u1) e act.frame act.live p1
  have loc1 : u1.regs.rsp+72 = cell os.profile a.b 72 := congrArg (fun x : Address => x+72) act.sp
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,5,[(.read,u1.regs.rsp+72,8)]⟩] u1 u2 at r1
  rw [p1,loc1] at r1
  have p2 : u2.rip = a.b.entry+310 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst310 u2
  have r2 := at_inst310 (s := u2) e act.frame act.live p2
  simp only [observe,p2] at r2
  have p3 : u3.rip = a.b.entry+313 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  have check : Cc.ne.eval u3.flags = decide (value ≠ 0) := by
    change Cc.ne.eval (Flags.logic .q u0.regs.rax u2.undefBit.1 u2.flags) = _
    have mask (w : Val) : w &&& 18446744073709551615#64 = w := BitVec.and_allOnes
    simp [v,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,mask]
    exact Bool.eq_iff_iff.mpr (by simp)
  have r3 := at_inst313 (s := u3) e act.frame act.live p3
  simp only [inst313,check,decide_eq_true_eq,observe] at r3
  by_cases zero : value = 0
  · rw [if_neg (fun bad => bad zero)] at r3
    rw [if_pos zero]
    have tgt : u3.rip+2 = a.b.entry+315 := by
      rw [p3,BitVec.add_assoc];rfl
    erw [tgt] at r3
    rw [p3] at r3
    exact ⟨_,r0.append (r1.append (r2.append (r3))),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,rfl,src,rfl,rfl⟩
  · rw [if_pos zero] at r3
    rw [if_neg zero]
    have canon : canonical (a.b.entry+330) = true :=
      (e.executable _ (e.geometry.site (d := 330) (by rw [size os];decide))).2
    have tgt : u3.rip+2+15 = a.b.entry+330 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r3
    rw [p3] at r3
    exact ⟨_,r0.append (r1.append (r2.append (r3))),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,rfl,src,rfl,rfl⟩

def firstPointerLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+334,3,[]⟩,
   ⟨b.entry+337,6,[]⟩]

theorem firstPointerScope (e : Loaded l a) : Scoped os.profile a.b (firstPointerLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 334)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 337)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem firstPointer (e : Loaded l a) {q : Input} {u0 : Cpu} {value : Address}
    (act : Active a q u0 334) (code : some u0.regs.rax = some value) :
    ∃ t, Path engine os.profile a.b (firstPointerLog os a.b) u0 t ∧
      Active a q t (if value = 0 then 747 else 343) ∧ bytes t.mem = bytes u0.mem ∧
      t.regs.rax = value ∧ t.regs.rdx = u0.regs.rdx ∧
      t.regs.rbp = u0.regs.rbp ∧
      t.regs.r12 = u0.regs.r12 := by
  have v := Option.some.inj code
  have p0 := act.pc
  let u1 := inst334 u0
  have r0 := at_inst334 (s := u0) e act.frame act.live p0
  simp only [observe,p0] at r0
  have p1 : u1.rip = a.b.entry+337 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have check : Cc.e.eval u1.flags = decide (value = 0) := by
    change Cc.e.eval (Flags.logic .q u0.regs.rax u0.undefBit.1 u0.flags) = _
    have mask (w : Val) : w &&& 18446744073709551615#64 = w := BitVec.and_allOnes
    simp [v,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,mask]
    exact Bool.eq_iff_iff.mpr (by simp)
  have r1 := at_inst337 (s := u1) e act.frame act.live p1
  simp only [inst337,check,decide_eq_true_eq,observe] at r1
  by_cases zero : value = 0
  · rw [if_pos zero] at r1
    rw [if_pos zero]
    have canon : canonical (a.b.entry+747) = true :=
      (e.executable _ (e.geometry.site (d := 747) (by rw [size os];decide))).2
    have tgt : u1.rip+6+404 = a.b.entry+747 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    rw [p1] at r1
    exact ⟨_,r0.append (r1),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,rfl,v,rfl,rfl,rfl⟩
  · rw [if_neg zero] at r1
    rw [if_neg zero]
    have tgt : u1.rip+6 = a.b.entry+343 := by
      rw [p1,BitVec.add_assoc];rfl
    erw [tgt] at r1
    rw [p1] at r1
    exact ⟨_,r0.append (r1),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,rfl,v,rfl,rfl,rfl⟩

def extraStatusLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+481,3,[]⟩,
   ⟨b.entry+484,2,[]⟩]

theorem extraStatusScope (e : Loaded l a) : Scoped os.profile a.b (extraStatusLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 481)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 484)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem extraStatus (e : Loaded l a) {q : Input} {u0 : Cpu} {value : Address}
    (act : Active a q u0 481) (code : some u0.regs.rax = some value) :
    ∃ t, Path engine os.profile a.b (extraStatusLog os a.b) u0 t ∧
      Active a q t (if value = 0 then 486 else 498) ∧ bytes t.mem = bytes u0.mem ∧
      t.regs.rbp = u0.regs.rbp ∧
      t.regs.r12 = u0.regs.r12 := by
  have v := Option.some.inj code
  have p0 := act.pc
  let u1 := inst481 u0
  have r0 := at_inst481 (s := u0) e act.frame act.live p0
  simp only [observe,p0] at r0
  have p1 : u1.rip = a.b.entry+484 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have check : Cc.ne.eval u1.flags = decide (value ≠ 0) := by
    change Cc.ne.eval (Flags.logic .q u0.regs.rax u0.undefBit.1 u0.flags) = _
    have mask (w : Val) : w &&& 18446744073709551615#64 = w := BitVec.and_allOnes
    simp [v,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,mask]
    exact Bool.eq_iff_iff.mpr (by simp)
  have r1 := at_inst484 (s := u1) e act.frame act.live p1
  simp only [inst484,check,decide_eq_true_eq,observe] at r1
  by_cases zero : value = 0
  · rw [if_neg (fun bad => bad zero)] at r1
    rw [if_pos zero]
    have tgt : u1.rip+2 = a.b.entry+486 := by
      rw [p1,BitVec.add_assoc];rfl
    erw [tgt] at r1
    rw [p1] at r1
    exact ⟨_,r0.append (r1),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,rfl,rfl,rfl⟩
  · rw [if_pos zero] at r1
    rw [if_neg zero]
    have canon : canonical (a.b.entry+498) = true :=
      (e.executable _ (e.geometry.site (d := 498) (by rw [size os];decide))).2
    have tgt : u1.rip+2+12 = a.b.entry+498 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    rw [p1] at r1
    exact ⟨_,r0.append (r1),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,rfl,rfl,rfl⟩

def extraPointerLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+500,3,[]⟩,
   ⟨b.entry+503,6,[]⟩]

theorem extraPointerScope (e : Loaded l a) : Scoped os.profile a.b (extraPointerLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 500)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 503)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem extraPointer (e : Loaded l a) {q : Input} {u0 : Cpu} {value : Address}
    (act : Active a q u0 500) (code : some u0.regs.rax = some value) :
    ∃ t, Path engine os.profile a.b (extraPointerLog os a.b) u0 t ∧
      Active a q t (if value = 0 then 747 else 509) ∧ bytes t.mem = bytes u0.mem ∧
      t.regs.rax = value ∧ t.regs.rdx = u0.regs.rdx ∧
      t.regs.rbp = u0.regs.rbp ∧
      t.regs.r12 = u0.regs.r12 := by
  have v := Option.some.inj code
  have p0 := act.pc
  let u1 := inst500 u0
  have r0 := at_inst500 (s := u0) e act.frame act.live p0
  simp only [observe,p0] at r0
  have p1 : u1.rip = a.b.entry+503 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have check : Cc.e.eval u1.flags = decide (value = 0) := by
    change Cc.e.eval (Flags.logic .q u0.regs.rax u0.undefBit.1 u0.flags) = _
    have mask (w : Val) : w &&& 18446744073709551615#64 = w := BitVec.and_allOnes
    simp [v,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,mask]
    exact Bool.eq_iff_iff.mpr (by simp)
  have r1 := at_inst503 (s := u1) e act.frame act.live p1
  simp only [inst503,check,decide_eq_true_eq,observe] at r1
  by_cases zero : value = 0
  · rw [if_pos zero] at r1
    rw [if_pos zero]
    have canon : canonical (a.b.entry+747) = true :=
      (e.executable _ (e.geometry.site (d := 747) (by rw [size os];decide))).2
    have tgt : u1.rip+6+238 = a.b.entry+747 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    rw [p1] at r1
    exact ⟨_,r0.append (r1),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,rfl,v,rfl,rfl,rfl⟩
  · rw [if_neg zero] at r1
    rw [if_neg zero]
    have tgt : u1.rip+6 = a.b.entry+509 := by
      rw [p1,BitVec.add_assoc];rfl
    erw [tgt] at r1
    rw [p1] at r1
    exact ⟨_,r0.append (r1),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,rfl,v,rfl,rfl,rfl⟩

end Quic.FrameAck.X86_64
