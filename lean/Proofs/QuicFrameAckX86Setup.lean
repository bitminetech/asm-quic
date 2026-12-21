import Proofs.QuicFrameAckWork
import Proofs.QuicFrameAckX86RequestSites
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

def held (a : Invocation os) : Slots :=
  (0,a.b.work+128)::(152,a.b.packet)::(144,a.b.result)::saved a.initial

structure Active (a : Invocation os) (q : Input) (t : Cpu) (i : Nat) : Prop where
  frame : Framed a t
  pc : t.rip = a.b.entry + BitVec.ofNat 64 i
  sp : t.regs.rsp = a.b.fp os.profile
  arena : t.regs.r15 = a.b.arena
  work : t.regs.r14 = a.b.work
  space : t.regs.r13 = q.space
  connection : t.regs.rbx = a.b.connection
  live : t.ms = none
  direction : t.flags.df = false
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient a.initial

def setupLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+17,3,[]⟩,
   ⟨b.entry+20,3,[]⟩,
   ⟨b.entry+23,3,[(.read,b.request,8)]⟩,
   ⟨b.entry+26,3,[]⟩,
   ⟨b.entry+29,4,[(.read,b.request+8,8)]⟩,
   ⟨b.entry+33,4,[(.read,b.request+16,8)]⟩,
   ⟨b.entry+37,4,[(.write,workAt b 96,8)]⟩,
   ⟨b.entry+41,8,[(.write,workAt b 104,8)]⟩,
   ⟨b.entry+49,4,[(.read,b.request+32,8)]⟩,
   ⟨b.entry+53,3,[]⟩,
   ⟨b.entry+56,8,[(.write,cell os.profile b 144,8)]⟩,
   ⟨b.entry+64,8,[(.write,cell os.profile b 152,8)]⟩,
   ⟨b.entry+72,7,[]⟩,
   ⟨b.entry+79,4,[(.write,cell os.profile b 0,8)]⟩,
   ⟨b.entry+83,3,[]⟩,
   ⟨b.entry+86,4,[]⟩,
   ⟨b.entry+90,4,[]⟩]

theorem setupScope (e : Loaded l a) : Scoped os.profile a.b (setupLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 17)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 20)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 23)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request,8)) (by simpa using g.requestRead (d := 0) (n := 8) (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 26)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 29)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+8,8)) (by simpa using g.requestRead (d := 8) (n := 8) (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 33)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+16,8)) (by simpa using g.requestRead (d := 16) (n := 8) (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 37)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,workAt a.b 96,8)) (show writes os.profile a.b (workAt a.b 96) 8 from
        .inr (.inl (g.workHit (d := 96) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 41)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,workAt a.b 104,8)) (show writes os.profile a.b (workAt a.b 104) 8 from
        .inr (.inl (g.workHit (d := 104) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 49)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+32,8)) (by simpa using g.requestRead (d := 32) (n := 8) (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 53)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 56)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 144,8)) (show writes os.profile a.b (cell os.profile a.b 144) 8 from
        .inr (.inr (.inr (g.frameWord (off := 144) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 64)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 152,8)) (show writes os.profile a.b (cell os.profile a.b 152) 8 from
        .inr (.inr (.inr (g.frameWord (off := 152) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 72)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 79)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 0,8)) (show writes os.profile a.b (cell os.profile a.b 0) 8 from
        .inr (.inr (.inr (g.frameWord (off := 0) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 83)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 86)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 90)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem setup (e : Loaded l a) {q : Input}
    (input : Arguments a.b (bytes a.initial.mem) q) (c : Children Cpu) :
    ∃ s t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (initLog os.profile a.b).map Observation.step) a.initial s ∧
      Path engine os.profile a.b (setupLog os a.b) s t ∧
      Working os.profile a.b (bytes a.initial.mem) (bytes t.mem) (held a) [(104,0),(96,q.kind)] ∧
      t.regs.rdi = a.b.packet ∧ t.regs.rsi = a.b.request+24 ∧ t.regs.rdx = a.b.work+64 ∧
      t.regs.r12 = a.b.packet + BitVec.ofNat 64 a.b.stop ∧
      Active a q t 94 := by
  obtain ⟨u0,beg,f0,bank,sp,p0,arena,request,packet,work,result,live,df,amb⟩ := prologue e c
  have g := e.geometry
  have args := bank.arguments g input
  have b0 := bank.working g (by
    intro i w mem
    simp only [initialSlots,saved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    have fs : frame os.profile = 216 := by cases os <;> rfl
    rw [fs]; omega)
  have r0 := at_inst17 (s := u0) e f0 live p0
  let u1 := inst17 u0
  change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+20 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst20 (s := u1) e f0 live p1
  let u2 := inst20 u1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+23 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have loc2 : u2.regs.rsi = a.b.request := by
    exact request
  have val0 : u2.mem.readSize .q (u2.regs.rsi) = BitVec.ofNat 64 a.b.conn := by
    erw [loc2,read_word _ _ (show a.b.request.toNat+8 ≤ 2^64 by simpa using g.requestFit (d := 0) (by decide))]
    exact args.conn
  have r2 := at_inst23 (s := u2) e f0 live p2
  let u3 := inst23 u2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,3,[(.read,u2.regs.rsi,8)]⟩] u2 u3 at r2
  rw [p2,loc2] at r2
  have p3 : u3.rip = a.b.entry+26 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst26 (s := u3) e f0 live p3
  let u4 := inst26 u3
  change Path engine os.profile a.b [⟨u3.rip,3,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+29 := by
    change u3.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  have loc4 : u4.regs.rsi+8 = a.b.request+8 := by
    exact congrArg (fun y : Address => y+8) request
  have val8 : u4.mem.readSize .q (u4.regs.rsi+8) = q.space := by
    erw [loc4,read_word _ _ (g.requestFit (d := 8) (by decide))]
    exact args.space
  have r4 := at_inst29 (s := u4) e f0 live p4
  let u5 := inst29 u4
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r4
  change Path engine os.profile a.b [⟨u4.rip,4,[(.read,u4.regs.rsi+8,8)]⟩] u4 u5 at r4
  rw [p4,loc4] at r4
  have p5 : u5.rip = a.b.entry+33 := by
    change u4.rip+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have loc5 : u5.regs.rsi+16 = a.b.request+16 := by
    exact congrArg (fun y : Address => y+16) request
  have val16 : u5.mem.readSize .q (u5.regs.rsi+16) = q.kind := by
    erw [loc5,read_word _ _ (g.requestFit (d := 16) (by decide))]
    exact args.kind
  have r5 := at_inst33 (s := u5) e f0 live p5
  let u6 := inst33 u5
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r5
  change Path engine os.profile a.b [⟨u5.rip,4,[(.read,u5.regs.rsi+16,8)]⟩] u5 u6 at r5
  rw [p5,loc5] at r5
  have p6 : u6.rip = a.b.entry+37 := by
    change u5.rip+4 = _
    rw [p5,BitVec.add_assoc];rfl
  have loc6 : u6.regs.r14+96 = workAt a.b 96 := by
    exact congrArg (fun y : Address => y+96) work
  have ok96 := (show writes os.profile a.b (workAt a.b 96) 8 from
        .inr (.inl (g.workHit (d := 96) (by decide) (by decide))))
  have r6 := at_inst37 (s := u6) e f0 live p6
  let u7 := inst37 u6
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r6
  change Path engine os.profile a.b [⟨u6.rip,4,[(.write,u6.regs.r14+96,8)]⟩] u6 u7 at r6
  rw [p6,loc6] at r6
  have p7 : u7.rip = a.b.entry+41 := by
    change u6.rip+4 = _
    rw [p6,BitVec.add_assoc];rfl
  have src96 : u6.regs.rax = q.kind := val16
  obtain ⟨f1,m96⟩ := store_at (s := u6) e f0 (t := u7) (w := q.kind) ok96 (by
    rw [← loc6,← src96];rfl)
  have b1 := b0.workWrite g (i := 96) (by decide)
    (by simp) m96
  have loc7 : u7.regs.r14+104 = workAt a.b 104 := by
    exact congrArg (fun y : Address => y+104) work
  have ok104 := (show writes os.profile a.b (workAt a.b 104) 8 from
        .inr (.inl (g.workHit (d := 104) (by decide) (by decide))))
  have r7 := at_inst41 (s := u7) e f1 live p7
  let u8 := inst41 u7
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r7
  change Path engine os.profile a.b [⟨u7.rip,8,[(.write,u7.regs.r14+104,8)]⟩] u7 u8 at r7
  rw [p7,loc7] at r7
  have p8 : u8.rip = a.b.entry+49 := by
    change u7.rip+8 = _
    rw [p7,BitVec.add_assoc];rfl
  obtain ⟨f2,m104⟩ := store_at (s := u7) e f1 (t := u8) (w := 0) ok104 (by
    rw [← loc7];rfl)
  have b2 := b1.workWrite g (i := 104) (by decide)
    (by simp) m104
  have loc8 : u8.regs.rsi+32 = a.b.request+32 := by
    exact congrArg (fun y : Address => y+32) request
  have val32 : u8.mem.readSize .q (u8.regs.rsi+32) = BitVec.ofNat 64 a.b.stop := by
    erw [loc8,read_word _ _ (g.requestFit (d := 32) (by decide))]
    have same : wordAt (bytes u8.mem) (a.b.request+32) = wordAt (bytes a.initial.mem) (a.b.request+32) :=
      sameWord g.args (Quic.HeapAlloc.Registered.inside_offset g.args (d := 32) (by change 32+8 ≤ 40;decide) (by decide))
        (fun x hit => Framed.outside (s := u8) f2 x (g.protectedRead (by simp) hit))
    exact same.trans input.stop
  have r8 := at_inst49 (s := u8) e f2 live p8
  let u9 := inst49 u8
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r8
  change Path engine os.profile a.b [⟨u8.rip,4,[(.read,u8.regs.rsi+32,8)]⟩] u8 u9 at r8
  rw [p8,loc8] at r8
  have p9 : u9.rip = a.b.entry+53 := by
    change u8.rip+4 = _
    rw [p8,BitVec.add_assoc];rfl
  have r9 := at_inst53 (s := u9) e f2 live p9
  let u10 := inst53 u9
  change Path engine os.profile a.b [⟨u9.rip,3,[]⟩] u9 u10 at r9
  rw [p9] at r9
  have p10 : u10.rip = a.b.entry+56 := by
    change u9.rip+3 = _
    rw [p9,BitVec.add_assoc];rfl
  have loc10 : u10.regs.rsp+144 = cell os.profile a.b 144 := by
    exact congrArg (fun y : Address => y+144) sp
  have ok144 := (show writes os.profile a.b (cell os.profile a.b 144) 8 from
        .inr (.inr (.inr (g.frameWord (off := 144) (by cases os <;> decide) (by decide)))))
  have r10 := at_inst56 (s := u10) e f2 live p10
  let u11 := inst56 u10
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r10
  change Path engine os.profile a.b [⟨u10.rip,8,[(.write,u10.regs.rsp+144,8)]⟩] u10 u11 at r10
  rw [p10,loc10] at r10
  have p11 : u11.rip = a.b.entry+64 := by
    change u10.rip+8 = _
    rw [p10,BitVec.add_assoc];rfl
  have src144 : u10.regs.r8 = a.b.result := result
  obtain ⟨f3,m144⟩ := store_at (s := u10) e f2 (t := u11) (w := a.b.result) ok144 (by
    rw [← loc10,← src144];rfl)
  have b3 := b2.stackWrite g (i := 144) (by cases os <;> decide)
    (by simp [initialSlots,saved]) m144
  have loc11 : u11.regs.rsp+152 = cell os.profile a.b 152 := by
    exact congrArg (fun y : Address => y+152) sp
  have ok152 := (show writes os.profile a.b (cell os.profile a.b 152) 8 from
        .inr (.inr (.inr (g.frameWord (off := 152) (by cases os <;> decide) (by decide)))))
  have r11 := at_inst64 (s := u11) e f3 live p11
  let u12 := inst64 u11
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r11
  change Path engine os.profile a.b [⟨u11.rip,8,[(.write,u11.regs.rsp+152,8)]⟩] u11 u12 at r11
  rw [p11,loc11] at r11
  have p12 : u12.rip = a.b.entry+72 := by
    change u11.rip+8 = _
    rw [p11,BitVec.add_assoc];rfl
  have src152 : u11.regs.rdx = a.b.packet := packet
  obtain ⟨f4,m152⟩ := store_at (s := u11) e f3 (t := u12) (w := a.b.packet) ok152 (by
    rw [← loc11,← src152];rfl)
  have b4 := b3.stackWrite g (i := 152) (by cases os <;> decide)
    (by simp [initialSlots,saved]) m152
  have r12 := at_inst72 (s := u12) e f4 live p12
  let u13 := inst72 u12
  change Path engine os.profile a.b [⟨u12.rip,7,[]⟩] u12 u13 at r12
  rw [p12] at r12
  have p13 : u13.rip = a.b.entry+79 := by
    change u12.rip+7 = _
    rw [p12,BitVec.add_assoc];rfl
  have loc13 : u13.regs.rsp = cell os.profile a.b 0 := by
    simp [cell];exact sp
  have ok0 := (show writes os.profile a.b (cell os.profile a.b 0) 8 from
        .inr (.inr (.inr (g.frameWord (off := 0) (by cases os <;> decide) (by decide)))))
  have r13 := at_inst79 (s := u13) e f4 live p13
  let u14 := inst79 u13
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r13
  change Path engine os.profile a.b [⟨u13.rip,4,[(.write,u13.regs.rsp,8)]⟩] u13 u14 at r13
  rw [p13,loc13] at r13
  have p14 : u14.rip = a.b.entry+83 := by
    change u13.rip+4 = _
    rw [p13,BitVec.add_assoc];rfl
  have src0 : u13.regs.rax = a.b.work+128 := congrArg (fun y : Address => y+128) work
  obtain ⟨f5,m0⟩ := store_at (s := u13) e f4 (t := u14) (w := a.b.work+128) ok0 (by
    rw [← loc13,← src0];rfl)
  have b5 := b4.stackWrite g (i := 0) (by cases os <;> decide)
    (by simp [initialSlots,saved]) m0
  have r14 := at_inst83 (s := u14) e f5 live p14
  let u15 := inst83 u14
  change Path engine os.profile a.b [⟨u14.rip,3,[]⟩] u14 u15 at r14
  rw [p14] at r14
  have p15 : u15.rip = a.b.entry+86 := by
    change u14.rip+3 = _
    rw [p14,BitVec.add_assoc];rfl
  have r15 := at_inst86 (s := u15) e f5 live p15
  let u16 := inst86 u15
  change Path engine os.profile a.b [⟨u15.rip,4,[]⟩] u15 u16 at r15
  rw [p15] at r15
  have p16 : u16.rip = a.b.entry+90 := by
    change u15.rip+4 = _
    rw [p15,BitVec.add_assoc];rfl
  have r16 := at_inst90 (s := u16) e f5 live p16
  let u17 := inst90 u16
  change Path engine os.profile a.b [⟨u16.rip,4,[]⟩] u16 u17 at r16
  rw [p16] at r16
  have p17 : u17.rip = a.b.entry+94 := by
    change u16.rip+4 = _
    rw [p16,BitVec.add_assoc];rfl
  have conn : u17.regs.rbx = a.b.connection := by
    change u2.mem.readSize .q u2.regs.rsi + u0.regs.rdi = _
    rw [val0,arena,BitVec.add_comm];rfl
  have stop : u17.regs.r12 = a.b.packet + BitVec.ofNat 64 a.b.stop := by
    change u8.mem.readSize .q (u8.regs.rsi+32) + u0.regs.rdx = _
    rw [val32,packet,BitVec.add_comm]
  exact ⟨u0,u17,beg,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append (r11.append (r12.append (r13.append (r14.append (r15.append (r16)))))))))))))))),
    b5,packet,congrArg (fun y : Address => y+24) request,congrArg (fun y : Address => y+64) work,
    stop,f5,p17,sp,arena,work,val8,conn,live,df,amb⟩

end Quic.FrameAck.X86_64
