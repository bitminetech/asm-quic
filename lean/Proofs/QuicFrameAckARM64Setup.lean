import Proofs.QuicFrameAckWork
import Proofs.QuicFrameAckARM64RequestSites
import Proofs.QuicFrameAckARM64SaveFrame

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def held (a : Invocation os) : Slots :=
  (216,a.b.packet)::(208,a.b.result)::saved a.initial

structure Active (a : Invocation os) (q : Input) (t : Arm64.State) (i : Nat) : Prop where
  frame : Framed a t
  pc : t.pc = a.b.entry + BitVec.ofNat 64 i
  sp : t.sp = a.b.fp os.profile
  arena : reg t 27 = a.b.arena
  work : reg t 28 = a.b.work
  space : reg t 22 = q.space
  connection : reg t 19 = a.b.connection
  ranges : reg t 23 = a.b.work+128
  live : t.status = .Running
  vectors : t.vregs = a.initial.vregs
  platform : reg t 18 = reg a.initial 18

def setupLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+28,4,[]⟩,
   ⟨b.entry+32,4,[]⟩,
   ⟨b.entry+36,4,[(.read,b.request,16)]⟩,
   ⟨b.entry+40,4,[]⟩,
   ⟨b.entry+44,4,[(.read,b.request+16,16)]⟩,
   ⟨b.entry+48,4,[(.write,workAt b 96,16)]⟩,
   ⟨b.entry+52,4,[(.read,b.request+32,8)]⟩,
   ⟨b.entry+56,4,[]⟩,
   ⟨b.entry+60,4,[(.write,cell os.profile b 208,16)]⟩,
   ⟨b.entry+64,4,[]⟩,
   ⟨b.entry+68,4,[]⟩,
   ⟨b.entry+72,4,[]⟩,
   ⟨b.entry+76,4,[]⟩]

theorem setupScope (e : Loaded l a) : Scoped os.profile a.b (setupLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 28)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 32)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 36)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request,16)) (by simpa using g.requestRead (d := 0) (n := 16) (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 40)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 44)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+16,16)) (by simpa using g.requestRead (d := 16) (n := 16) (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 48)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,workAt a.b 96,16)) (show writes os.profile a.b (workAt a.b 96) 16 from
        .inr (.inl (g.workHit (d := 96) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 52)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+32,8)) (by simpa using g.requestRead (d := 32) (n := 8) (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 56)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 60)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 208,16)) (show writes os.profile a.b (cell os.profile a.b 208) 16 from
        .inr (.inr (.inr (g.frameWord (off := 208) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 64)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 68)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 72)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 76)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem setup (e : Loaded l a) {q : Input}
    (input : Arguments a.b (bytes a.initial.mem) q) (c : Children Arm64.State) :
    ∃ s t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (initLog os.profile a.b).map Observation.step) a.initial s ∧
      Path engine os.profile a.b (setupLog os a.b) s t ∧
      Working os.profile a.b (bytes a.initial.mem) (bytes t.mem) (held a) [(104,0),(96,q.kind)] ∧
      reg t 0 = a.b.packet ∧ reg t 1 = a.b.request+24 ∧ reg t 2 = a.b.work+64 ∧
      reg t 21 = a.b.packet + BitVec.ofNat 64 a.b.stop ∧
      Active a q t 80 := by
  obtain ⟨u0,beg,f0,bank,sp,p0,arena,request,packet,work,result,live,vec,platform⟩ := prologue e c
  have g := e.geometry
  have args := bank.arguments g input
  have b0 := bank.working g (by
    intro i w mem
    simp only [initialSlots,saved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    have fs : frame os.profile = 224 := by cases os <;> rfl
    rw [fs]; omega)
  simp at sp
  have r0 := at_inst28 (s := u0) e f0 live p0
  let u1 := inst28 u0
  change Path engine os.profile a.b [⟨a.b.entry+28,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+32 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst32 (s := u1) e f0 live p1
  let u2 := inst32 u1
  change Path engine os.profile a.b [⟨a.b.entry+32,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+36 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have loc2 : reg u2 1 = a.b.request := by
    exact request
  have val0 : u2.mem.read64 (reg u2 1) = BitVec.ofNat 64 a.b.conn := by
    erw [loc2,read_word _ _ (show a.b.request.toNat+8 ≤ 2^64 by simpa using g.requestFit (d := 0) (by decide))]
    exact args.conn
  have hi2 : reg u2 1+0+8 = a.b.request+8 := by
    rw [loc2,BitVec.add_assoc];rfl
  have val8 : u2.mem.read64 (reg u2 1+0+8) = q.space := by
    erw [hi2,read_word _ _ (g.requestFit (d := 8) (by decide))]
    exact args.space
  have r2 := at_inst36 (s := u2) e f0 live p2
    (Framed.read (s := u2) e f0 _ _ (by rw [loc2]; exact (by simpa using g.requestRead (d := 0) (n := 8) (by decide) (by decide))))
    (Framed.read (s := u2) e f0 _ _ (by rw [hi2]; exact (by simpa using g.requestRead (d := 8) (n := 8) (by decide) (by decide))))
  let u3 := inst36 u2
  change Path engine os.profile a.b [⟨a.b.entry+36,4,[(.read,reg u2 1,16)]⟩] u2 u3 at r2
  rw [loc2] at r2
  have p3 : u3.pc = a.b.entry+40 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst40 (s := u3) e f0 live p3
  let u4 := inst40 u3
  change Path engine os.profile a.b [⟨a.b.entry+40,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+44 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have loc4 : reg u4 1+16 = a.b.request+16 := by
    exact congrArg (fun y : Address => y+16) request
  have val16 : u4.mem.read64 (reg u4 1+16) = q.kind := by
    erw [loc4,read_word _ _ (g.requestFit (d := 16) (by decide))]
    exact args.kind
  have hi4 : reg u4 1+16+8 = a.b.request+24 := by
    rw [loc4,BitVec.add_assoc];rfl
  have r4 := at_inst44 (s := u4) e f0 live p4
    (Framed.read (s := u4) e f0 _ _ (by rw [loc4]; exact (by simpa using g.requestRead (d := 16) (n := 8) (by decide) (by decide))))
    (Framed.read (s := u4) e f0 _ _ (by rw [hi4]; exact (by simpa using g.requestRead (d := 24) (n := 8) (by decide) (by decide))))
  let u5 := inst44 u4
  change Path engine os.profile a.b [⟨a.b.entry+44,4,[(.read,reg u4 1+16,16)]⟩] u4 u5 at r4
  rw [loc4] at r4
  have p5 : u5.pc = a.b.entry+48 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have loc5 : reg u5 28+96 = workAt a.b 96 := by
    exact congrArg (fun y : Address => y+96) work
  have ok96 := (show writes os.profile a.b (workAt a.b 96) 8 from
        .inr (.inl (g.workHit (d := 96) (by decide) (by decide))))
  have hi5 : reg u5 28+96+8 = workAt a.b 104 := by
    rw [loc5,workAt,workAt,BitVec.add_assoc];rfl
  have ok104 := (show writes os.profile a.b (workAt a.b 104) 8 from
        .inr (.inl (g.workHit (d := 104) (by decide) (by decide))))
  have r5 := at_inst48 (s := u5) e f0 live p5
    (Framed.write (s := u5) e f0 _ _ (by rw [loc5]; exact ok96))
    (Framed.write (s := u5) e f0 _ _ (by rw [hi5]; exact ok104))
  let u6 := inst48 u5
  change Path engine os.profile a.b [⟨a.b.entry+48,4,[(.write,reg u5 28+96,16)]⟩] u5 u6 at r5
  rw [loc5] at r5
  have p6 : u6.pc = a.b.entry+52 := by
    change u5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  have src96 : reg u5 9 = q.kind := val16
  let mid5 := {u5 with mem := u5.mem.write64 (workAt a.b 96) (q.kind)}
  obtain ⟨f1,m96⟩ := store_at (s := u5) e f0 (t := mid5) (w := q.kind) ok96 (rfl)
  have b1 := b0.workWrite g (i := 96) (by decide)
    (by simp) m96
  obtain ⟨f2,m104⟩ := store_at (s := mid5) e f1 (t := u6) (w := 0) ok104 (by
    dsimp only [mid5]
    rw [← hi5,← loc5,← src96];rfl)
  have b2 := b1.workWrite g (i := 104) (by decide)
    (by simp) m104
  have loc6 : reg u6 1+32 = a.b.request+32 := by
    exact congrArg (fun y : Address => y+32) request
  have val32 : u6.mem.read64 (reg u6 1+32) = BitVec.ofNat 64 a.b.stop := by
    erw [loc6,read_word _ _ (g.requestFit (d := 32) (by decide))]
    have same : wordAt (bytes u6.mem) (a.b.request+32) = wordAt (bytes a.initial.mem) (a.b.request+32) :=
      sameWord g.args (Quic.HeapAlloc.Registered.inside_offset g.args (d := 32) (by change 32+8 ≤ 40;decide) (by decide))
        (fun x hit => Framed.outside (s := u6) f2 x (g.protectedRead (by simp) hit))
    exact same.trans input.stop
  have r6 := at_inst52 (s := u6) e f2 live p6
    (Framed.read (s := u6) e f2 _ _ (by rw [loc6]; exact (by simpa using g.requestRead (d := 32) (n := 8) (by decide) (by decide))))
  let u7 := inst52 u6
  change Path engine os.profile a.b [⟨a.b.entry+52,4,[(.read,reg u6 1+32,8)]⟩] u6 u7 at r6
  rw [loc6] at r6
  have p7 : u7.pc = a.b.entry+56 := by
    change u6.pc+4 = _
    rw [p6,BitVec.add_assoc];rfl
  have r7 := at_inst56 (s := u7) e f2 live p7
  let u8 := inst56 u7
  change Path engine os.profile a.b [⟨a.b.entry+56,4,[]⟩] u7 u8 at r7
  have p8 : u8.pc = a.b.entry+60 := by
    change u7.pc+4 = _
    rw [p7,BitVec.add_assoc];rfl
  have loc8 : u8.sp+208 = cell os.profile a.b 208 := by
    exact congrArg (fun y : Address => y+208) sp
  have al : u8.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    change u0.sp.toNat%16 = 0
    rw [sp];exact g.fp_aligned
  have ok208 := (show writes os.profile a.b (cell os.profile a.b 208) 8 from
        .inr (.inr (.inr (g.frameWord (off := 208) (by cases os <;> decide) (by decide)))))
  have hi8 : u8.sp+208+8 = cell os.profile a.b 216 := by
    rw [loc8,cell,cell,BitVec.add_assoc];rfl
  have ok216 := (show writes os.profile a.b (cell os.profile a.b 216) 8 from
        .inr (.inr (.inr (g.frameWord (off := 216) (by cases os <;> decide) (by decide)))))
  have r8 := at_inst60 (s := u8) e f2 live p8 al
    (Framed.write (s := u8) e f2 _ _ (by rw [loc8]; exact ok208))
    (Framed.write (s := u8) e f2 _ _ (by rw [hi8]; exact ok216))
  let u9 := inst60 u8
  change Path engine os.profile a.b [⟨a.b.entry+60,4,[(.write,u8.sp+208,16)]⟩] u8 u9 at r8
  rw [loc8] at r8
  have p9 : u9.pc = a.b.entry+64 := by
    change u8.pc+4 = _
    rw [p8,BitVec.add_assoc];rfl
  have src208 : reg u8 4 = a.b.result := result
  let mid8 := {u8 with mem := u8.mem.write64 (cell os.profile a.b 208) (a.b.result)}
  obtain ⟨f3,m208⟩ := store_at (s := u8) e f2 (t := mid8) (w := a.b.result) ok208 (rfl)
  have b3 := b2.stackWrite g (i := 208) (by cases os <;> decide)
    (by simp [initialSlots,saved]) m208
  have src216 : reg u8 2 = a.b.packet := packet
  obtain ⟨f4,m216⟩ := store_at (s := mid8) e f3 (t := u9) (w := a.b.packet) ok216 (by
    dsimp only [mid8]
    rw [← hi8,← loc8,← src208,← src216];rfl)
  have b4 := b3.stackWrite g (i := 216) (by cases os <;> decide)
    (by simp [initialSlots,saved]) m216
  have r9 := at_inst64 (s := u9) e f4 live p9
  let u10 := inst64 u9
  change Path engine os.profile a.b [⟨a.b.entry+64,4,[]⟩] u9 u10 at r9
  have p10 : u10.pc = a.b.entry+68 := by
    change u9.pc+4 = _
    rw [p9,BitVec.add_assoc];rfl
  have r10 := at_inst68 (s := u10) e f4 live p10
  let u11 := inst68 u10
  change Path engine os.profile a.b [⟨a.b.entry+68,4,[]⟩] u10 u11 at r10
  have p11 : u11.pc = a.b.entry+72 := by
    change u10.pc+4 = _
    rw [p10,BitVec.add_assoc];rfl
  have r11 := at_inst72 (s := u11) e f4 live p11
  let u12 := inst72 u11
  change Path engine os.profile a.b [⟨a.b.entry+72,4,[]⟩] u11 u12 at r11
  have p12 : u12.pc = a.b.entry+76 := by
    change u11.pc+4 = _
    rw [p11,BitVec.add_assoc];rfl
  have r12 := at_inst76 (s := u12) e f4 live p12
  let u13 := inst76 u12
  change Path engine os.profile a.b [⟨a.b.entry+76,4,[]⟩] u12 u13 at r12
  have p13 : u13.pc = a.b.entry+80 := by
    change u12.pc+4 = _
    rw [p12,BitVec.add_assoc];rfl
  have conn : reg u13 19 = a.b.connection := by
    change reg u0 0 + u2.mem.read64 (reg u2 1) = _
    rw [val0,arena];rfl
  have stop : reg u13 21 = a.b.packet + BitVec.ofNat 64 a.b.stop := by
    change reg u0 2 + u6.mem.read64 (reg u6 1+32) = _
    rw [val32,packet]
  exact ⟨u0,u13,beg,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append (r11.append (r12)))))))))))),
    b4,packet,congrArg (fun y : Address => y+24) request,congrArg (fun y : Address => y+64) work,
    stop,f4,p13,sp,arena,work,val8,conn,congrArg (fun y : Address => y+128) work,live,vec,platform⟩

end Quic.FrameAck.ARM64
