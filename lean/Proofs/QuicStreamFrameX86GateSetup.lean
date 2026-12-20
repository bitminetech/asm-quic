import Proofs.QuicStreamFrameReadWord
import Proofs.QuicStreamFrameX86GateSites

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

def gateSetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+35,9,[(.write,cell p b 112,8)]⟩,
   ⟨b.entry+44,4,[(.read,b.request+32,8)]⟩,
   ⟨b.entry+48,3,[]⟩,
   ⟨b.entry+51,4,[]⟩,
   ⟨b.entry+55,4,[]⟩,
   ⟨b.entry+59,5,[]⟩,
   ⟨b.entry+64,5,[]⟩]

theorem gateSetupScope (e : Loaded l a) : Scoped os.profile a.b (gateSetupLog os.profile a.b) := by
  have g := e.geometry
  have fs : frame os.profile = 184 := by cases os <;> rfl
  refine Scoped.cons (g.observed (d := 35)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 112,8)) (show writes os.profile a.b (cell os.profile a.b 112) 8 from
      .inr (.inr (.inr (g.frameWord (off := 112) (by rw [fs];decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 44)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+32,8)) (show reads os.profile a.b (a.b.request+32) 8 from
      .inr (.inr (.inl (g.requestRead (d := 32) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 48)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 51)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 55)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 59)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 64)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure BeforeGate (a : Invocation os) (t : Cpu) : Prop where
  frame : Framed a t
  pc : t.rip = a.b.entry + 69
  bank : Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem)
    ((112,1)::saved a.initial)
  sp : t.regs.rsp = a.b.fp os.profile
  arena : t.regs.r15 = a.b.arena
  stream : t.regs.rbp = a.b.stream
  request : t.regs.r13 = a.b.request
  packet : t.regs.rbx = a.b.packet
  output : t.regs.r12 = a.b.output
  report : t.regs.r14 = a.b.report
  arg0 : t.regs.rdi = a.b.connection
  arg1 : t.regs.rsi = a.b.packet + 40
  arg2 : t.regs.rdx = a.b.request + 40
  arg3 : t.regs.rcx = cell os.profile a.b 112
  arg4 : t.regs.r8 = cell os.profile a.b 120
  live : t.ms = none
  direction : t.flags.df = false
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient a.initial

def gatePrefix (p : Profile) (b : Buffers) : List Event :=
  initLog p b ++ moveLog b ++ gateSetupLog p b

theorem gateSetup (e : Loaded l a) (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (gatePrefix os.profile a.b).map Observation.step)
      a.initial t ∧ BeforeGate a t := by
  obtain ⟨u0,beg,f0,bank,sp,p0,arena,stream,request,packet,output,report,live,df,amb⟩ := moveArguments e c
  have g := e.geometry
  have valid : (a.b.request+32).toNat+8 ≤ 2^64 :=
    subvalid g.args (g.requestRead (d := 32) (by decide))
  have fs : frame os.profile = 184 := by cases os <;> rfl
  have wr : writes os.profile a.b (cell os.profile a.b 112) 8 :=
    .inr (.inr (.inr (g.frameWord (off := 112) (by rw [fs];decide) (by decide))))
  let u1 := inst35 u0
  have slot : u0.regs.rsp+112 = cell os.profile a.b 112 := by
    change u0.regs.rsp+112 = _
    rw [sp]; rfl
  have r0 := at_inst35 e f0 live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,9,[(.write,u0.regs.rsp+112,8)]⟩] u0 u1 at r0
  rw [p0,slot] at r0
  obtain ⟨f1,mem⟩ := store_at e f0 (t := u1) (w := 1) wr (by rw [← slot];rfl)
  have bank1 := bank.push (i := 112) (w := 1) g (by rw [fs];decide) (by decide)
    (by simp [initialSlots,saved]) mem
  have p1 : u1.rip = a.b.entry + 44 := by
    change u0.rip + 9 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst44 u1
  have loc : u1.regs.r13+32 = a.b.request+32 := by
    change u0.regs.r13+32 = _
    rw [request]
  have value : u1.mem.readSize .q (u1.regs.r13+32) = BitVec.ofNat 64 a.b.connOffset := by
    rw [loc,read_word _ _ valid]
    exact bank1.conn g e.fields (read_word _ _ valid)
  have r1 := at_inst44 e f1 live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,4,[(.read,u1.regs.r13+32,8)]⟩] u1 u2 at r1
  rw [p1,loc] at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.rip = a.b.entry + 48 := by
    change u1.rip + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst48 u2
  have r2 := at_inst48 e f2 live p2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry + 51 := by
    change u2.rip + 3 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst51 u3
  have r3 := at_inst51 e f3 live p3
  change Path engine os.profile a.b [⟨u3.rip,4,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 55 := by
    change u3.rip + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst55 u4
  have r4 := at_inst55 e f4 live p4
  change Path engine os.profile a.b [⟨u4.rip,4,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry + 59 := by
    change u4.rip + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst59 u5
  have r5 := at_inst59 e f5 live p5
  change Path engine os.profile a.b [⟨u5.rip,5,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.rip = a.b.entry + 64 := by
    change u5.rip + 5 = _
    rw [p5,BitVec.add_assoc]; rfl
  let u7 := inst64 u6
  have r6 := at_inst64 e f6 live p6
  change Path engine os.profile a.b [⟨u6.rip,5,[]⟩] u6 u7 at r6
  rw [p6] at r6
  have f7 : Framed a u7 := f6
  have p7 : u7.rip = a.b.entry + 69 := by
    change u6.rip + 5 = _
    rw [p6,BitVec.add_assoc]; rfl
  have tail : Path engine os.profile a.b (gateSetupLog os.profile a.b) u0 u7 :=
    r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6))))))
  refine ⟨u7,?_,f7,p7,bank1,sp,arena,stream,request,packet,output,report,
    ?_,?_,?_,?_,?_,live,df,amb⟩
  · unfold gatePrefix
    rw [List.map_append,List.map_append]
    exact .append beg (.block tail (gateSetupScope e))
  · change u1.mem.readSize .q (u1.regs.r13+32) + u0.regs.r15 = _
    rw [value,arena,BitVec.add_comm]; rfl
  · exact congrArg (· + 40) packet
  · exact congrArg (· + 40) request
  · exact slot
  · exact congrArg (· + 120) sp

end Quic.StreamFrame.X86_64
