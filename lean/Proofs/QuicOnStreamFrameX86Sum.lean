import Proofs.QuicOnStreamFrameX86Arithmetic

namespace Quic.OnStreamFrame.X86_64

open X86
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

structure Epilogue (a : Invocation os) (m : Bytes) (s : Cpu) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.ms = none
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  sp : s.regs.rsp = frameBase (buffers a)

variable {m : Bytes}

theorem Epilogue.atPC (c : Epilogue a m s) {off : Nat}
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 off) : At a s off :=
  ⟨pc,c.live,c.frame⟩

structure Prepared (a : Invocation os) (s : Cpu) : Prop where
  base : Epilogue a (original a) s
  state : s.regs.r15 = a.b.state
  output : s.regs.r14 = a.b.output
  inputAddr : s.regs.r12 = a.b.request
  payload : s.regs.r13 = a.b.data
  stop : s.regs.rbx = Registered.stop a.input
  arg : s.regs.rdi = a.b.state
  req : s.regs.rsi = a.b.request

def sumLog (p : Buffers) : List Event :=
  [⟨p.entry + 10, 4, []⟩,
   ⟨p.entry + 14, 3, []⟩,
   ⟨p.entry + 17, 3, []⟩,
   ⟨p.entry + 20, 3, []⟩,
   ⟨p.entry + 23, 3, []⟩,
   ⟨p.entry + 26, 5, [(.read, p.request + 16, 8)]⟩,
   ⟨p.entry + 31, 5, [(.read, p.request + 24, 8)]⟩]

theorem sum (e : Loaded load a) (c : Pushed a s 0 10) :
    ∃ t, Runs a (sumLog (buffers a)) s t ∧ Prepared a t ∧ At a t 36 ∧
      Cc.b.eval t.flags = decide (2^64 ≤ a.input.size.stop) := by
  obtain ⟨view,spill⟩ := c.saving.done
  have lo := requestCell e.geometry 16 (by decide) (by decide)
  have hi := requestCell e.geometry 24 (by decide) (by decide)
  have pos : s.mem.readSize .q (a.b.request+16) = first a.input :=
    (read_word _ _ lo.fit).trans (firstRead a.input view e.geometry)
  have len : s.mem.readSize .q (a.b.request+24) = count a.input :=
    (read_word _ _ hi.fit).trans (countRead a.input view e.geometry)
  have state : s.regs.rdi = a.b.state := by rw [c.regs]; exact e.state
  have req : s.regs.rsi = a.b.request := by rw [c.regs]; exact e.request
  have data : s.regs.rdx = a.b.data := by rw [c.regs]; exact e.data
  have dest : s.regs.rcx = a.b.output := by rw [c.regs]; exact e.output
  have p6 := c.atPC
  let u7 := op4883ec28 s
  have r6 := site6 e p6
  have p7 : At a u7 14 := by
    refine ⟨?_,p6.live,p6.frame⟩
    change s.rip + 4 = _
    rw [p6.pc,BitVec.add_assoc]
    rfl
  let u8 := op4989ff u7
  have r7 := site7 e p7
  have p8 : At a u8 17 := by
    refine ⟨?_,p7.live,p7.frame⟩
    change u7.rip + 3 = _
    rw [p7.pc,BitVec.add_assoc]
    rfl
  let u9 := op4989f4 u8
  have r8 := site8 e p8
  have p9 : At a u9 20 := by
    refine ⟨?_,p8.live,p8.frame⟩
    change u8.rip + 3 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl
  let u10 := op4989d5 u9
  have r9 := site9 e p9
  have p10 : At a u10 23 := by
    refine ⟨?_,p9.live,p9.frame⟩
    change u9.rip + 3 = _
    rw [p9.pc,BitVec.add_assoc]
    rfl
  let u11 := op4989ce u10
  have r10 := site10 e p10
  have p11 : At a u11 26 := by
    refine ⟨?_,p10.live,p10.frame⟩
    change u10.rip + 3 = _
    rw [p10.pc,BitVec.add_assoc]
    rfl
  let u12 := op498b5c2410 u11
  have r11 := site11 e p11
  have p12 : At a u12 31 := by
    refine ⟨?_,p11.live,p11.frame⟩
    change u11.rip + 5 = _
    rw [p11.pc,BitVec.add_assoc]
    rfl
  let u13 := op49035c2418 u12
  have r12 := site12 e p12
  have p13 : At a u13 36 := by
    refine ⟨?_,p12.live,p12.frame⟩
    change u12.rip + 5 = _
    rw [p12.pc,BitVec.add_assoc]
    rfl
  have run := r6.append (r7.append (r8.append (r9.append (r10.append (r11.append (r12))))))
  simp only [observe,p6.pc,p7.pc,p8.pc,p9.pc,p10.pc,p11.pc,p12.pc,List.cons_append,List.nil_append] at run
  have start : u12.regs.rbx = first a.input := by
    change s.mem.readSize .q (s.regs.rsi+16) = _
    rw [req,pos]
  have n : u12.mem.readSize .q (u12.regs.r12+24) = count a.input := by
    change s.mem.readSize .q (s.regs.rsi+24) = _
    rw [req,len]
  refine ⟨u13,?_,⟨⟨c.atPC.frame,view,spill,c.atPC.live,c.ambient,?_⟩,state,dest,req,
    data,?_,state,req⟩,p13,?_⟩
  · have ptr : u11.regs.r12 = (buffers a).request := req
    have ptr' : u12.regs.r12 = (buffers a).request := req
    simpa [sumLog,Ea.addr,Ea.offset,Regs.get,ptr,ptr',Size.bytes] using run
  · change s.regs.rsp - 40 = _
    rw [c.sp]
    unfold frameBase
    bv_omega
  · change u12.regs.rbx + u12.mem.readSize .q (u12.regs.r12+24) = _
    rw [start,n,stopEq]
  · change Cc.b.eval (Flags.add .q u12.regs.rbx
      (u12.mem.readSize .q (u12.regs.r12+24)) u12.flags) = _
    rw [addCarry,start,n,firstNat,countNat]
    rfl

end Quic.OnStreamFrame.X86_64
