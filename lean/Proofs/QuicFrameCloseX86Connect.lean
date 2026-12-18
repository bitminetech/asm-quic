import Proofs.QuicFrameCloseX86Push

namespace Quic.FrameClose.X86_64

open X86
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

structure Control (a : Invocation os) (m : Bytes) (s : Cpu) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.ms = none
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  reserved : s.regs.r14 = a.initial.regs.r14 ∧
    s.regs.r15 = a.initial.regs.r15
  sp : s.regs.rsp = frameBase (buffers a)
  state : s.regs.rbx = (buffers a).state
  now : s.regs.rbp = (buffers a).now
  request : s.regs.r12 = a.b.request

variable {m : Bytes}

theorem Control.atPC (c : Control a m s) {off : Nat}
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 off) : At a s off :=
  ⟨pc,c.live,c.frame⟩

def connectLog (p : Buffers) : List Event :=
  [⟨p.entry + 6, 4, []⟩,
   ⟨p.entry + 10, 3, []⟩,
   ⟨p.entry + 13, 3, []⟩,
   ⟨p.entry + 16, 3, []⟩,
   ⟨p.entry + 19, 3, []⟩]

theorem connect (e : Loaded load a) (c : Pushed a s 0 6) :
    ∃ t, Runs a (connectLog (buffers a)) s t ∧ Control a (original a) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 22 ∧
      t.regs.rdi = a.b.packet ∧
      t.regs.rsi = a.b.request ∧
      t.regs.rdx = frameBase a.b := by
  obtain ⟨view,spill⟩ := c.saving.done
  have packet : s.regs.rdi = (buffers a).packet := Eq.trans (congrArg (·.rdi) c.regs) e.packet
  have request : s.regs.rsi = (buffers a).request := Eq.trans (congrArg (·.rsi) c.regs) e.request
  have state : s.regs.rdx = (buffers a).state := Eq.trans (congrArg (·.rdx) c.regs) e.state
  have now : s.regs.rcx = (buffers a).now := Eq.trans (congrArg (·.rcx) c.regs) e.clock
  have sp : s.regs.rsp - 40 = frameBase (buffers a) := by
    rw [c.sp,frameBase]
    bv_omega
  have p4 := c.atPC
  let u5 := op4883ec28 s
  have r4 := site4 e p4
  have p5 : At a u5 10 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change s.rip + 4 = _
    rw [p4.pc,BitVec.add_assoc]
    rfl
  let u6 := op4889d3 u5
  have r5 := site5 e p5
  have p6 : At a u6 13 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u5.rip + 3 = _
    rw [p5.pc,BitVec.add_assoc]
    rfl
  let u7 := op4889cd u6
  have r6 := site6 e p6
  have p7 : At a u7 16 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u6.rip + 3 = _
    rw [p6.pc,BitVec.add_assoc]
    rfl
  let u8 := op4989f4 u7
  have r7 := site7 e p7
  have p8 : At a u8 19 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u7.rip + 3 = _
    rw [p7.pc,BitVec.add_assoc]
    rfl
  let u9 := op4889e2 u8
  have r8 := site8 e p8
  have p9 : At a u9 22 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u8.rip + 3 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl
  refine ⟨u9,?_,⟨p9.frame,view,spill,p9.live,c.ambient,
      ⟨congrArg (·.r14) c.regs,congrArg (·.r15) c.regs⟩,
      sp,state,now,request⟩,p9.pc,packet,request,sp⟩
  have run := ((((r4.append r5).append r6).append r7).append r8)
  simp only [observe,p4.pc,p5.pc,p6.pc,p7.pc,p8.pc,List.cons_append,List.nil_append] at run
  exact run

end Quic.FrameClose.X86_64
