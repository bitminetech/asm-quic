import Proofs.QuicStreamFrameReadWord
import Proofs.QuicStreamFrameARM64GateSites

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

def gateSetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+56,4,[(.read,b.request+32,8)]⟩,
   ⟨b.entry+60,4,[]⟩,
   ⟨b.entry+64,4,[]⟩,
   ⟨b.entry+68,4,[]⟩,
   ⟨b.entry+72,4,[(.write,cell p b 112,8)]⟩,
   ⟨b.entry+76,4,[]⟩,
   ⟨b.entry+80,4,[]⟩,
   ⟨b.entry+84,4,[]⟩,
   ⟨b.entry+88,4,[]⟩,
   ⟨b.entry+92,4,[]⟩]

theorem gateSetupScope (e : Loaded l a) : Scoped os.profile a.b (gateSetupLog os.profile a.b) := by
  have g := e.geometry
  have fs : frame os.profile = 224 := by cases os <;> rfl
  refine Scoped.cons (g.observed (d := 56)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+32,8)) (show reads os.profile a.b (a.b.request+32) 8 from
      .inr (.inr (.inl (g.requestRead (d := 32) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 60)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 64)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 68)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 72)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 112,8)) (show writes os.profile a.b (cell os.profile a.b 112) 8 from
      .inr (.inr (.inr (g.frameWord (off := 112) (by rw [fs];decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 76)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 80)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 84)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 88)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 92)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure BeforeGate (a : Invocation os) (t : Arm64.State) : Prop where
  frame : Framed a t
  pc : t.pc = a.b.entry + 96
  bank : Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem)
    ((112,1)::saved a.initial)
  sp : t.sp = a.b.fp os.profile
  arena : reg t 27 = a.b.arena
  stream : reg t 20 = a.b.stream
  request : reg t 22 = a.b.request
  packet : reg t 23 = a.b.packet
  output : reg t 21 = a.b.output
  report : reg t 25 = a.b.report
  connection : reg t 19 = a.b.connection
  space : reg t 26 = a.b.request + 40
  arg0 : reg t 0 = a.b.connection
  arg1 : reg t 1 = a.b.packet + 40
  arg2 : reg t 2 = a.b.request + 40
  arg3 : reg t 3 = cell os.profile a.b 112
  arg4 : reg t 4 = cell os.profile a.b 120
  live : t.status = .Running
  vectors : t.vregs = a.initial.vregs
  platform : reg t 18 = reg a.initial 18

def gatePrefix (p : Profile) (b : Buffers) : List Event :=
  initLog p b ++ moveLog b ++ gateSetupLog p b

theorem gateSetup (e : Loaded l a) (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (gatePrefix os.profile a.b).map Observation.step)
      a.initial t ∧ BeforeGate a t := by
  obtain ⟨u0,beg,f0,bank,sp,p0,arena,stream,request,packet,output,report,live,vec,x18⟩ := moveArguments e c
  have g := e.geometry
  have valid : (a.b.request+32).toNat+8 ≤ 2^64 :=
    subvalid g.args (g.requestRead (d := 32) (by decide))
  have fs : frame os.profile = 224 := by cases os <;> rfl
  have wr : writes os.profile a.b (cell os.profile a.b 112) 8 :=
    .inr (.inr (.inr (g.frameWord (off := 112) (by rw [fs];decide) (by decide))))
  let u1 := inst56 u0
  have loc : reg u0 22+32 = a.b.request+32 := by
    change reg u0 22+32 = _
    rw [request]
  have value : u0.mem.read64 (reg u0 22+32) = BitVec.ofNat 64 a.b.connOffset := by
    rw [loc,read_word _ _ valid]
    exact bank.conn g e.fields (read_word _ _ valid)
  have r0 := at_inst56 e f0 live p0
    (f0.read e _ _ (by rw [loc];exact .inr (.inr (.inl (g.requestRead (d := 32) (by decide))))) )
  change Path engine os.profile a.b [⟨a.b.entry + 56,4,[(.read,reg u0 22+32,8)]⟩] u0 u1 at r0
  rw [loc] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 60 := by
    change u0.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst60 u1
  have r1 := at_inst60 e f1 live p1
  change Path engine os.profile a.b [⟨a.b.entry + 60,4,[]⟩] u1 u2 at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.pc = a.b.entry + 64 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst64 u2
  have r2 := at_inst64 e f2 live p2
  change Path engine os.profile a.b [⟨a.b.entry + 64,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 68 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst68 u3
  have r3 := at_inst68 e f3 live p3
  change Path engine os.profile a.b [⟨a.b.entry + 68,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 72 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst72 u4
  have slot : u4.sp+112 = cell os.profile a.b 112 := by
    change u0.sp+112 = _
    rw [sp]; rfl
  have al : u4.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    change u0.sp.toNat % 16 = 0
    rw [sp]; exact g.fp_aligned
  have r4 := at_inst72 e f4 live p4 al (f4.write e _ _ (by rw [slot];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry + 72,4,[(.write,u4.sp+112,8)]⟩] u4 u5 at r4
  rw [slot] at r4
  obtain ⟨f5,mem⟩ := store_at e f4 (t := u5) (w := 1) wr (by rw [← slot];rfl)
  have bank1 := bank.push (i := 112) (w := 1) g (by rw [fs];decide) (by decide)
    (by simp [initialSlots,saved]) mem
  have p5 : u5.pc = a.b.entry + 76 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst76 u5
  have r5 := at_inst76 e f5 live p5
  change Path engine os.profile a.b [⟨a.b.entry + 76,4,[]⟩] u5 u6 at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.pc = a.b.entry + 80 := by
    change u5.pc + 4 = _
    rw [p5,BitVec.add_assoc]; rfl
  let u7 := inst80 u6
  have r6 := at_inst80 e f6 live p6
  change Path engine os.profile a.b [⟨a.b.entry + 80,4,[]⟩] u6 u7 at r6
  have f7 : Framed a u7 := f6
  have p7 : u7.pc = a.b.entry + 84 := by
    change u6.pc + 4 = _
    rw [p6,BitVec.add_assoc]; rfl
  let u8 := inst84 u7
  have r7 := at_inst84 e f7 live p7
  change Path engine os.profile a.b [⟨a.b.entry + 84,4,[]⟩] u7 u8 at r7
  have f8 : Framed a u8 := f7
  have p8 : u8.pc = a.b.entry + 88 := by
    change u7.pc + 4 = _
    rw [p7,BitVec.add_assoc]; rfl
  let u9 := inst88 u8
  have r8 := at_inst88 e f8 live p8
  change Path engine os.profile a.b [⟨a.b.entry + 88,4,[]⟩] u8 u9 at r8
  have f9 : Framed a u9 := f8
  have p9 : u9.pc = a.b.entry + 92 := by
    change u8.pc + 4 = _
    rw [p8,BitVec.add_assoc]; rfl
  let u10 := inst92 u9
  have r9 := at_inst92 e f9 live p9
  change Path engine os.profile a.b [⟨a.b.entry + 92,4,[]⟩] u9 u10 at r9
  have f10 : Framed a u10 := f9
  have p10 : u10.pc = a.b.entry + 96 := by
    change u9.pc + 4 = _
    rw [p9,BitVec.add_assoc]; rfl
  have tail : Path engine os.profile a.b (gateSetupLog os.profile a.b) u0 u10 :=
    r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9)))))))))
  refine ⟨u10,?_,f10,p10,bank1,sp,arena,stream,request,packet,output,report,
    ?_,?_,?_,?_,?_,?_,?_,live,vec,x18⟩
  · unfold gatePrefix
    rw [List.map_append,List.map_append]
    exact .append beg (.block tail (gateSetupScope e))
  · change reg u0 27 + u0.mem.read64 (reg u0 22+32) = _
    rw [arena,value]; rfl
  · exact congrArg (· + 40) request
  · change reg u0 27 + u0.mem.read64 (reg u0 22+32) = _
    rw [arena,value]; rfl
  · exact congrArg (· + 40) packet
  · exact congrArg (· + 40) request
  · exact slot
  · exact congrArg (· + 120) sp

end Quic.StreamFrame.ARM64
