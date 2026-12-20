import Proofs.QuicStreamOutIndex
import Proofs.QuicStreamOutReadWord
import Proofs.QuicStreamOutARM64IndexSites

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

def indexSetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+32,4,[]⟩,
   ⟨b.entry+36,4,[]⟩,
   ⟨b.entry+40,4,[]⟩,
   ⟨b.entry+44,4,[]⟩,
   ⟨b.entry+48,4,[(.read,b.request,16)]⟩,
   ⟨b.entry+52,4,[]⟩,
   ⟨b.entry+56,4,[]⟩,
   ⟨b.entry+60,4,[(.read,b.request+24,16)]⟩,
   ⟨b.entry+64,4,[]⟩,
   ⟨b.entry+68,4,[]⟩,
   ⟨b.entry+72,4,[(.write,cell p b 80,8)]⟩,
   ⟨b.entry+76,4,[]⟩,
   ⟨b.entry+80,4,[(.write,cell p b 0,8)]⟩,
   ⟨b.entry+84,4,[]⟩,
   ⟨b.entry+88,4,[]⟩,
   ⟨b.entry+92,4,[]⟩]

theorem indexSetupScope (e : Loaded l a) : Scoped os.profile a.b (indexSetupLog os.profile a.b) := by
  have g := e.geometry
  have fs : frame os.profile = 192 := by cases os <;> rfl
  refine Scoped.cons (g.observed (d := 32)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 36)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 40)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 44)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 48)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request,16)) (show reads os.profile a.b (a.b.request) 16 from
      .inr (.inl (by simpa [Buffers.args] using Quic.HeapAlloc.Registered.inside_offset g.args (d := 0) (w := 16) (by change 0 + 16 ≤ 40;decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 52)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 56)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 60)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+24,16)) (show reads os.profile a.b (a.b.request+24) 16 from
      .inr (.inl (by simpa [Buffers.args] using Quic.HeapAlloc.Registered.inside_offset g.args (d := 24) (w := 16) (by change 24 + 16 ≤ 40;decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 64)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 68)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 72)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 80,8)) (show writes os.profile a.b (cell os.profile a.b 80) 8 from
      .inr (.inr (.inr (.inr (g.frameWord (off := 80) (by rw [fs];decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 76)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 80)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 0,8)) (show writes os.profile a.b (cell os.profile a.b 0) 8 from
      .inr (.inr (.inr (.inr (g.frameWord (off := 0) (by rw [fs];decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 84)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 88)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 92)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def indexSlots (a : Invocation os) : List (Nat × Address) :=
  (0,BitVec.ofNat 64 a.b.streamOffset)::(80,a.b.cursor)::saved a.initial

structure BeforeIndex (a : Invocation os) (t : Arm64.State) : Prop where
  frame : Framed a t
  pc : t.pc = a.b.entry + 96
  bank : Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (indexSlots a)
  sp : t.sp = a.b.fp os.profile
  arena : reg t 27 = a.b.arena
  packet : reg t 23 = a.b.packet
  stream : reg t 20 = a.b.stream
  connection : reg t 19 = a.b.connection
  cursor : reg t 21 = a.b.cursor
  limit : reg t 22 = a.b.cursor + BitVec.ofNat 64 a.b.q.room
  report : reg t 28 = a.b.report
  space : reg t 26 = a.b.request+16
  table : reg t 0 = tablePtr a.b
  input : reg t 1 = indexInput os.profile a.b
  output : reg t 2 = indexOutput os.profile a.b
  live : t.status = .Running
  vectors : t.vregs = a.initial.vregs
  platform : reg t 18 = reg a.initial 18

def indexPrefix (p : Profile) (b : Buffers) : List Event :=
  initLog p b ++ indexSetupLog p b

theorem indexSetup (e : Loaded l a) (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (indexPrefix os.profile a.b).map Observation.step)
      a.initial t ∧ BeforeIndex a t := by
  obtain ⟨u0,beg,f0,bank,sp,p0,arena,request,packet,output,report,live,vec,x18⟩ := prologue e c
  have g := e.geometry
  have fs : frame os.profile = 192 := by cases os <;> rfl
  let u1 := inst32 u0
  have r0 := at_inst32 e f0 live p0
  change Path engine os.profile a.b [⟨a.b.entry + 32,4,[]⟩] u0 u1 at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 36 := by
    change u0.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst36 u1
  have r1 := at_inst36 e f1 live p1
  change Path engine os.profile a.b [⟨a.b.entry + 36,4,[]⟩] u1 u2 at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.pc = a.b.entry + 40 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst40 u2
  have r2 := at_inst40 e f2 live p2
  change Path engine os.profile a.b [⟨a.b.entry + 40,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 44 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst44 u3
  have r3 := at_inst44 e f3 live p3
  change Path engine os.profile a.b [⟨a.b.entry + 44,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 48 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst48 u4
  have loc4 : reg u4 1 = a.b.request := by
    change reg u0 1 = _
    rw [request]
  have rd0 : Quic.HeapFree.Registered.inside a.b.args (a.b.request) 8 := by
    simpa using g.requestRead (d := 0) (by decide)
  have fit0 : (a.b.request).toNat+8 ≤ 2^64 := subvalid g.args rd0
  have v0 : u4.mem.read64 (reg u4 1) = BitVec.ofNat 64 a.b.streamOffset := by
    rw [loc4,read_word _ _ fit0]
    exact bank.offset g e.fields (read_word _ _ fit0)
  have loc4b : reg u4 1+8 = a.b.request+8 := by rw [loc4]
  have rd8 : Quic.HeapFree.Registered.inside a.b.args (a.b.request+8) 8 := by
    simpa using g.requestRead (d := 8) (by decide)
  have fit8 : (a.b.request+8).toNat+8 ≤ 2^64 := subvalid g.args rd8
  have v8 : u4.mem.read64 (reg u4 1+8) = BitVec.ofNat 64 a.b.connOffset := by
    rw [loc4b,read_word _ _ fit8]
    exact bank.conn g e.fields (read_word _ _ fit8)
  have r4 := at_inst48 e f4 live p4
    (f4.read e _ _ (by rw [loc4];exact .inr (.inl rd0)))
    (f4.read e _ _ (by rw [loc4b];exact .inr (.inl rd8)))
  change Path engine os.profile a.b [⟨a.b.entry + 48,4,[(.read,reg u4 1,16)]⟩] u4 u5 at r4
  rw [loc4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry + 52 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst52 u5
  have r5 := at_inst52 e f5 live p5
  change Path engine os.profile a.b [⟨a.b.entry + 52,4,[]⟩] u5 u6 at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.pc = a.b.entry + 56 := by
    change u5.pc + 4 = _
    rw [p5,BitVec.add_assoc]; rfl
  let u7 := inst56 u6
  have r6 := at_inst56 e f6 live p6
  change Path engine os.profile a.b [⟨a.b.entry + 56,4,[]⟩] u6 u7 at r6
  have f7 : Framed a u7 := f6
  have p7 : u7.pc = a.b.entry + 60 := by
    change u6.pc + 4 = _
    rw [p6,BitVec.add_assoc]; rfl
  let u8 := inst60 u7
  have loc7 : reg u7 1+24 = a.b.request+24 := by
    change reg u0 1+24 = _
    rw [request]
  have rd24 : Quic.HeapFree.Registered.inside a.b.args (a.b.request+24) 8 := by
    simpa using g.requestRead (d := 24) (by decide)
  have fit24 : (a.b.request+24).toNat+8 ≤ 2^64 := subvalid g.args rd24
  have v24 : u7.mem.read64 (reg u7 1+24) = BitVec.ofNat 64 a.b.q.room := by
    rw [loc7,read_word _ _ fit24]
    exact bank.room g e.fields (read_word _ _ fit24)
  have loc7b : reg u7 1+24+8 = a.b.request+32 := by rw [loc7,BitVec.add_assoc];rfl
  have rd32 : Quic.HeapFree.Registered.inside a.b.args (a.b.request+32) 8 := by
    simpa using g.requestRead (d := 32) (by decide)
  have fit32 : (a.b.request+32).toNat+8 ≤ 2^64 := subvalid g.args rd32
  have v32 : u7.mem.read64 (reg u7 1+24+8) = BitVec.ofNat 64 a.b.q.skip := by
    rw [loc7b,read_word _ _ fit32]
    exact bank.skip g e.fields (read_word _ _ fit32)
  have r7 := at_inst60 e f7 live p7
    (f7.read e _ _ (by rw [loc7];exact .inr (.inl rd24)))
    (f7.read e _ _ (by rw [loc7b];exact .inr (.inl rd32)))
  change Path engine os.profile a.b [⟨a.b.entry + 60,4,[(.read,reg u7 1+24,16)]⟩] u7 u8 at r7
  rw [loc7] at r7
  have f8 : Framed a u8 := f7
  have p8 : u8.pc = a.b.entry + 64 := by
    change u7.pc + 4 = _
    rw [p7,BitVec.add_assoc]; rfl
  let u9 := inst64 u8
  have r8 := at_inst64 e f8 live p8
  change Path engine os.profile a.b [⟨a.b.entry + 64,4,[]⟩] u8 u9 at r8
  have f9 : Framed a u9 := f8
  have p9 : u9.pc = a.b.entry + 68 := by
    change u8.pc + 4 = _
    rw [p8,BitVec.add_assoc]; rfl
  let u10 := inst68 u9
  have r9 := at_inst68 e f9 live p9
  change Path engine os.profile a.b [⟨a.b.entry + 68,4,[]⟩] u9 u10 at r9
  have f10 : Framed a u10 := f9
  have p10 : u10.pc = a.b.entry + 72 := by
    change u9.pc + 4 = _
    rw [p9,BitVec.add_assoc]; rfl
  let u11 := inst72 u10
  have loc10 : u10.sp+80 = cell os.profile a.b 80 := by
    change u0.sp+80 = _
    rw [sp]; rfl
  have cur : reg u10 21 = a.b.cursor := by
    change reg u0 3 + u7.mem.read64 (reg u7 1+24+8) = _
    rw [v32,output]; rfl
  have wr10 : writes os.profile a.b (cell os.profile a.b 80) 8 :=
    .inr (.inr (.inr (.inr (g.frameWord (off := 80) (by rw [fs];decide) (by decide)))))
  have al10 : u10.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    change u0.sp.toNat % 16 = 0
    rw [sp]; exact g.fp_aligned
  have r10 := at_inst72 e f10 live p10 al10 (f10.write e _ _ (by rw [loc10];exact wr10))
  change Path engine os.profile a.b [⟨a.b.entry + 72,4,[(.write,u10.sp+80,8)]⟩] u10 u11 at r10
  rw [loc10] at r10
  obtain ⟨f11,mem10⟩ := store_at e f10 (t := u11) (w := a.b.cursor) wr10
    (by rw [← loc10,← cur];rfl)
  have bank11 := bank.push (i := 80) (w := a.b.cursor) g (by rw [fs];decide) (by decide)
    (by simp [initialSlots,saved]) mem10
  have p11 : u11.pc = a.b.entry + 76 := by
    change u10.pc + 4 = _
    rw [p10,BitVec.add_assoc]; rfl
  let u12 := inst76 u11
  have r11 := at_inst76 e f11 live p11
  change Path engine os.profile a.b [⟨a.b.entry + 76,4,[]⟩] u11 u12 at r11
  have f12 : Framed a u12 := f11
  have p12 : u12.pc = a.b.entry + 80 := by
    change u11.pc + 4 = _
    rw [p11,BitVec.add_assoc]; rfl
  let u13 := inst80 u12
  have loc12 : u12.sp = cell os.profile a.b 0 := by
    change u0.sp = _
    rw [sp]; simp [cell]
  have diff : reg u12 9 = BitVec.ofNat 64 a.b.streamOffset := by
    change (reg u0 0 + u4.mem.read64 (reg u4 1)) - reg u0 0 = _
    rw [v0,BitVec.add_comm (reg u0 0),BitVec.add_sub_cancel]
  have wr12 : writes os.profile a.b (cell os.profile a.b 0) 8 :=
    .inr (.inr (.inr (.inr (g.frameWord (off := 0) (by rw [fs];decide) (by decide)))))
  have al12 : u12.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    change u0.sp.toNat % 16 = 0
    rw [sp]; exact g.fp_aligned
  have r12 := at_inst80 e f12 live p12 al12 (f12.write e _ _ (by rw [loc12];exact wr12))
  change Path engine os.profile a.b [⟨a.b.entry + 80,4,[(.write,u12.sp,8)]⟩] u12 u13 at r12
  rw [loc12] at r12
  obtain ⟨f13,mem12⟩ := store_at e f12 (t := u13) (w := BitVec.ofNat 64 a.b.streamOffset) wr12
    (by rw [← loc12,← diff];rfl)
  have bank13 := bank11.push (i := 0) (w := BitVec.ofNat 64 a.b.streamOffset) g (by rw [fs];decide) (by decide)
    (by simp [initialSlots,saved]) mem12
  have p13 : u13.pc = a.b.entry + 84 := by
    change u12.pc + 4 = _
    rw [p12,BitVec.add_assoc]; rfl
  let u14 := inst84 u13
  have r13 := at_inst84 e f13 live p13
  change Path engine os.profile a.b [⟨a.b.entry + 84,4,[]⟩] u13 u14 at r13
  have f14 : Framed a u14 := f13
  have p14 : u14.pc = a.b.entry + 88 := by
    change u13.pc + 4 = _
    rw [p13,BitVec.add_assoc]; rfl
  let u15 := inst88 u14
  have r14 := at_inst88 e f14 live p14
  change Path engine os.profile a.b [⟨a.b.entry + 88,4,[]⟩] u14 u15 at r14
  have f15 : Framed a u15 := f14
  have p15 : u15.pc = a.b.entry + 92 := by
    change u14.pc + 4 = _
    rw [p14,BitVec.add_assoc]; rfl
  let u16 := inst92 u15
  have r15 := at_inst92 e f15 live p15
  change Path engine os.profile a.b [⟨a.b.entry + 92,4,[]⟩] u15 u16 at r15
  have f16 : Framed a u16 := f15
  have p16 : u16.pc = a.b.entry + 96 := by
    change u15.pc + 4 = _
    rw [p15,BitVec.add_assoc]; rfl
  have tail : Path engine os.profile a.b (indexSetupLog os.profile a.b) u0 u16 :=
    r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append (r11.append (r12.append (r13.append (r14.append (r15)))))))))))))))
  refine ⟨u16,?_,f16,p16,bank13,sp,arena,packet,?_,?_,cur,?_,report,?_, ?_,?_,?_,live,vec,x18⟩
  · unfold indexPrefix
    rw [List.map_append]
    exact .append beg (.block tail (indexSetupScope e))
  · change reg u0 0 + u4.mem.read64 (reg u4 1) = _
    rw [v0,arena]; rfl
  · change reg u0 0 + u4.mem.read64 (reg u4 1+8) = _
    rw [v8,arena]; rfl
  · change reg u10 21 + u7.mem.read64 (reg u7 1+24) = _
    rw [v24,cur]
  · exact congrArg (· + 16) request
  · exact congrArg (· + 928) arena
  · have ofst : indexOffset os.profile = 0 := by cases os <;> rfl
    rw [indexInput,ofst]
    simpa using sp
  · have ofst : indexOffset os.profile = 0 := by cases os <;> rfl
    rw [indexOutput,ofst]
    exact congrArg (· + 8) sp

end Quic.StreamOut.ARM64
