import Proofs.QuicFrameAckX86Arguments
import Proofs.QuicFrameAckClip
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

theorem different (a b : Address) (f : Flags) :
    Cc.ne.eval (Flags.sub .q a b f) = decide (a ≠ b) := by
  have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,mask]
  bv_omega

theorem unsignedHi (a b : Address) (f : Flags) :
    Cc.a.eval (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  have h := different a b f
  have k := unsignedCarry a b f
  change (!((Flags.sub .q a b f).zf)) = _ at h
  change (!((Flags.sub .q a b f).cf)) = _ at k
  change ((!((Flags.sub .q a b f).cf)) && (!((Flags.sub .q a b f).zf))) = _
  rw [h,k]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,ne_eq,←BitVec.toNat_inj]
  omega

def firstPrepareLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+227,5,[(.write,cell os.profile b 64,8)]⟩,
   ⟨b.entry+232,5,[(.write,cell os.profile b 72,8)]⟩,
   ⟨b.entry+237,3,[]⟩,
   ⟨b.entry+240,3,[]⟩,
   ⟨b.entry+243,5,[]⟩,
   ⟨b.entry+248,3,[]⟩,
   ⟨b.entry+251,4,[]⟩,
   ⟨b.entry+255,5,[(.write,cell os.profile b 40,8)]⟩,
   ⟨b.entry+260,3,[]⟩]

theorem firstPrepareScope (e : Loaded l a) : Scoped os.profile a.b (firstPrepareLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 227)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 64,8)) (.inr (.inr (.inr (g.frameWord (off := 64) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 232)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 72,8)) (.inr (.inr (.inr (g.frameWord (off := 72) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 237)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 240)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 243)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 248)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 251)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 255)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 40,8)) (.inr (.inr (.inr (g.frameWord (off := 40) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 260)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem firstPrepare (e : Loaded l a) {q : Input} {u0 : Cpu} {cur last : Address}
    {m : Bytes} {wire : Wire} {xs ys : Slots}
    (seg : Segment a.b m cur last wire) (act : Active a q u0 227)
    (bank : Working os.profile a.b m (bytes u0.mem) xs ys)
    (away : ∀ j ∈ xs.map Prod.fst, 88 ≤ j ∨ j+8 ≤ 32)
    (cursor : u0.regs.rdi = cur) (stop : u0.regs.rsi = last) :
    ∃ t, Path engine os.profile a.b (firstPrepareLog os a.b) u0 t ∧
      Active a q t 263 ∧
      Working os.profile a.b m (bytes t.mem) ((40,clipped .first wire)::((72,last)::(64,cur)::xs)) ys ∧
      t.regs.rdi = cur ∧
      t.regs.r8 = clipped .first wire ∧
      t.regs.r9 = 0 ∧
      t.regs.rbp = u0.regs.rbp ∧
      t.regs.r12 = u0.regs.r12 := by
  have g := e.geometry
  have p0 := act.pc
  have loc0 : u0.regs.rsp+64 = cell os.profile a.b 64 := congrArg (fun y : Address => y+64) act.sp
  have ok0 : writes os.profile a.b (cell os.profile a.b 64) 8 := (.inr (.inr (.inr (g.frameWord (off := 64) (by cases os <;> decide) (by decide)))))
  let u1 := inst227 u0
  have r0 := at_inst227 (s := u0) e act.frame act.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get,p0] at r0
  change Path engine os.profile a.b [⟨a.b.entry+227,5,[(.write,u0.regs.rsp+64,8)]⟩] u0 u1 at r0
  rw [loc0] at r0
  obtain ⟨f1,m1⟩ := store_at (s := u0) e act.frame (t := u1) (w := cur)
    ok0 (by rw [← loc0,← cursor];rfl)
  have b1 := bank.stackWrite g (i := 64) (by cases os <;> decide) (by
    intro j hj
    have sep := away j hj
    omega) m1
  have p1 : u1.rip = a.b.entry+232 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have loc1 : u1.regs.rsp+72 = cell os.profile a.b 72 := congrArg (fun y : Address => y+72) act.sp
  have ok1 : writes os.profile a.b (cell os.profile a.b 72) 8 := (.inr (.inr (.inr (g.frameWord (off := 72) (by cases os <;> decide) (by decide)))))
  let u2 := inst232 u1
  have r1 := at_inst232 (s := u1) e f1 act.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get,p1] at r1
  change Path engine os.profile a.b [⟨a.b.entry+232,5,[(.write,u1.regs.rsp+72,8)]⟩] u1 u2 at r1
  rw [loc1] at r1
  obtain ⟨f2,m2⟩ := store_at (s := u1) e f1 (t := u2) (w := last)
    ok1 (by rw [← loc1,← stop];rfl)
  have b2 := b1.stackWrite g (i := 72) (by cases os <;> decide) (by
    intro j hj
    simp only [List.map_cons,List.mem_cons] at hj
    rcases hj with rfl|hj
    all_goals first | decide | have := away j hj; omega) m2
  have p2 : u2.rip = a.b.entry+237 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst237 u2
  have r2 := at_inst237 (s := u2) e f2 act.live p2
  simp [observe,p2] at r2
  have p3 : u3.rip = a.b.entry+240 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst240 u3
  have r3 := at_inst240 (s := u3) e f2 act.live p3
  simp [observe,p3] at r3
  have p4 : u4.rip = a.b.entry+243 := by
    change u3.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst243 u4
  have r4 := at_inst243 (s := u4) e f2 act.live p4
  simp [observe,p4] at r4
  have p5 : u5.rip = a.b.entry+248 := by
    change u4.rip+5 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst248 u5
  have r5 := at_inst248 (s := u5) e f2 act.live p5
  simp [observe,p5] at r5
  have p6 : u6.rip = a.b.entry+251 := by
    change u5.rip+3 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst251 u6
  have r6 := at_inst251 (s := u6) e f2 act.live p6
  simp [observe,p6] at r6
  have p7 : u7.rip = a.b.entry+255 := by
    change u6.rip+4 = _
    rw [p6,BitVec.add_assoc];rfl
  have loc7 : u7.regs.rsp+40 = cell os.profile a.b 40 := congrArg (fun y : Address => y+40) act.sp
  have ok7 : writes os.profile a.b (cell os.profile a.b 40) 8 := (.inr (.inr (.inr (g.frameWord (off := 40) (by cases os <;> decide) (by decide)))))
  have value : u7.regs.r8 = clipped .first wire := by
    have pick : (if Cc.a.eval (Flags.sub .q (last-cur) 8 u5.flags) then 8 else last-cur) = clipped .first wire := by
      rw [seg.clip,unsignedHi]
      simp only [decide_eq_true_eq,← Nat.not_le]
      rw [ite_not];rfl
    rw [← cursor,← stop] at pick
    exact pick
  let u8 := inst255 u7
  have r7 := at_inst255 (s := u7) e f2 act.live p7
  simp [observe,Ea.addr,Ea.offset,Regs.get,p7] at r7
  change Path engine os.profile a.b [⟨a.b.entry+255,5,[(.write,u7.regs.rsp+40,8)]⟩] u7 u8 at r7
  rw [loc7] at r7
  obtain ⟨f8,m8⟩ := store_at (s := u7) e f2 (t := u8) (w := clipped .first wire)
    ok7 (by rw [← loc7,← value];rfl)
  have b8 := b2.stackWrite g (i := 40) (by cases os <;> decide) (by
    intro j hj
    simp only [List.map_cons,List.mem_cons] at hj
    rcases hj with rfl|rfl|hj
    all_goals first | decide | have := away j hj; omega) m8
  have p8 : u8.rip = a.b.entry+260 := by
    change u7.rip+5 = _
    rw [p7,BitVec.add_assoc];rfl
  let u9 := inst260 u8
  have r8 := at_inst260 (s := u8) e f8 act.live p8
  simp [observe,p8] at r8
  have p9 : u9.rip = a.b.entry+263 := by
    change u8.rip+3 = _
    rw [p8,BitVec.add_assoc];rfl
  exact ⟨u9,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8)))))))),
    ⟨f8,p9,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,
    b8,cursor,value,rfl,rfl,rfl⟩

def extraPrepareLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+413,5,[(.write,cell os.profile b 80,8)]⟩,
   ⟨b.entry+418,3,[]⟩,
   ⟨b.entry+421,3,[]⟩,
   ⟨b.entry+424,5,[]⟩,
   ⟨b.entry+429,3,[]⟩,
   ⟨b.entry+432,4,[]⟩,
   ⟨b.entry+436,5,[(.write,cell os.profile b 48,8)]⟩,
   ⟨b.entry+441,3,[]⟩]

theorem extraPrepareScope (e : Loaded l a) : Scoped os.profile a.b (extraPrepareLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 413)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 80,8)) (.inr (.inr (.inr (g.frameWord (off := 80) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 418)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 421)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 424)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 429)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 432)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 436)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 48,8)) (.inr (.inr (.inr (g.frameWord (off := 48) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 441)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem extraPrepare (e : Loaded l a) {q : Input} {u0 : Cpu} {cur last : Address}
    {m : Bytes} {wire : Wire} {xs ys : Slots}
    (seg : Segment a.b m cur last wire) (act : Active a q u0 413)
    (bank : Working os.profile a.b m (bytes u0.mem) xs ys)
    (away : ∀ j ∈ xs.map Prod.fst, 88 ≤ j ∨ j+8 ≤ 32)
    (cursor : u0.regs.rdi = cur) (stop : u0.regs.rsi = last) :
    ∃ t, Path engine os.profile a.b (extraPrepareLog os a.b) u0 t ∧
      Active a q t 444 ∧
      Working os.profile a.b m (bytes t.mem) ((48,clipped .extra wire)::((80,cur)::xs)) ys ∧
      t.regs.rdi = cur ∧
      t.regs.r8 = clipped .extra wire ∧
      t.regs.r9 = 0 ∧
      t.regs.rbp = u0.regs.rbp ∧
      t.regs.r12 = u0.regs.r12 := by
  have g := e.geometry
  have p0 := act.pc
  have loc0 : u0.regs.rsp+80 = cell os.profile a.b 80 := congrArg (fun y : Address => y+80) act.sp
  have ok0 : writes os.profile a.b (cell os.profile a.b 80) 8 := (.inr (.inr (.inr (g.frameWord (off := 80) (by cases os <;> decide) (by decide)))))
  let u1 := inst413 u0
  have r0 := at_inst413 (s := u0) e act.frame act.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get,p0] at r0
  change Path engine os.profile a.b [⟨a.b.entry+413,5,[(.write,u0.regs.rsp+80,8)]⟩] u0 u1 at r0
  rw [loc0] at r0
  obtain ⟨f1,m1⟩ := store_at (s := u0) e act.frame (t := u1) (w := cur)
    ok0 (by rw [← loc0,← cursor];rfl)
  have b1 := bank.stackWrite g (i := 80) (by cases os <;> decide) (by
    intro j hj
    have sep := away j hj
    omega) m1
  have p1 : u1.rip = a.b.entry+418 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst418 u1
  have r1 := at_inst418 (s := u1) e f1 act.live p1
  simp [observe,p1] at r1
  have p2 : u2.rip = a.b.entry+421 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst421 u2
  have r2 := at_inst421 (s := u2) e f1 act.live p2
  simp [observe,p2] at r2
  have p3 : u3.rip = a.b.entry+424 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst424 u3
  have r3 := at_inst424 (s := u3) e f1 act.live p3
  simp [observe,p3] at r3
  have p4 : u4.rip = a.b.entry+429 := by
    change u3.rip+5 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst429 u4
  have r4 := at_inst429 (s := u4) e f1 act.live p4
  simp [observe,p4] at r4
  have p5 : u5.rip = a.b.entry+432 := by
    change u4.rip+3 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst432 u5
  have r5 := at_inst432 (s := u5) e f1 act.live p5
  simp [observe,p5] at r5
  have p6 : u6.rip = a.b.entry+436 := by
    change u5.rip+4 = _
    rw [p5,BitVec.add_assoc];rfl
  have loc6 : u6.regs.rsp+48 = cell os.profile a.b 48 := congrArg (fun y : Address => y+48) act.sp
  have ok6 : writes os.profile a.b (cell os.profile a.b 48) 8 := (.inr (.inr (.inr (g.frameWord (off := 48) (by cases os <;> decide) (by decide)))))
  have value : u6.regs.r8 = clipped .extra wire := by
    have pick : (if Cc.a.eval (Flags.sub .q (last-cur) 16 u4.flags) then 16 else last-cur) = clipped .extra wire := by
      rw [seg.clip,unsignedHi]
      simp only [decide_eq_true_eq,← Nat.not_le]
      rw [ite_not];rfl
    rw [← cursor,← stop] at pick
    exact pick
  let u7 := inst436 u6
  have r6 := at_inst436 (s := u6) e f1 act.live p6
  simp [observe,Ea.addr,Ea.offset,Regs.get,p6] at r6
  change Path engine os.profile a.b [⟨a.b.entry+436,5,[(.write,u6.regs.rsp+48,8)]⟩] u6 u7 at r6
  rw [loc6] at r6
  obtain ⟨f7,m7⟩ := store_at (s := u6) e f1 (t := u7) (w := clipped .extra wire)
    ok6 (by rw [← loc6,← value];rfl)
  have b7 := b1.stackWrite g (i := 48) (by cases os <;> decide) (by
    intro j hj
    simp only [List.map_cons,List.mem_cons] at hj
    rcases hj with rfl|hj
    all_goals first | decide | have := away j hj; omega) m7
  have p7 : u7.rip = a.b.entry+441 := by
    change u6.rip+5 = _
    rw [p6,BitVec.add_assoc];rfl
  let u8 := inst441 u7
  have r7 := at_inst441 (s := u7) e f7 act.live p7
  simp [observe,p7] at r7
  have p8 : u8.rip = a.b.entry+444 := by
    change u7.rip+3 = _
    rw [p7,BitVec.add_assoc];rfl
  exact ⟨u8,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7))))))),
    ⟨f7,p8,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,
    b7,cursor,value,rfl,rfl,rfl⟩

end Quic.FrameAck.X86_64
