import Proofs.QuicRecordSentRequest
import Proofs.QuicRecordSentX86Push

namespace Quic.RecordSent.X86_64

open X86
open Quic.Baseline Quic.RecordSent.Registered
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
  request : s.regs.rbp = (buffers a).request
  conn : s.regs.r12 = a.b.conn a.x

variable {m : Bytes}

theorem Control.atPC (c : Control a m s) {off : Nat}
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 off) : At a s off :=
  ⟨pc,c.live,c.frame⟩

def connectLog (p : Buffers) : List Event :=
  [⟨p.entry + 6, 4, []⟩,
   ⟨p.entry + 10, 3, []⟩,
   ⟨p.entry + 13, 3, []⟩,
   ⟨p.entry + 16, 4, [(.read,p.request,8)]⟩,
   ⟨p.entry + 20, 3, []⟩,
   ⟨p.entry + 23, 3, []⟩,
   ⟨p.entry + 26, 8, []⟩,
   ⟨p.entry + 34, 5, []⟩]

theorem connect (e : Loaded load a) (c : Pushed a s 0 6) :
    ∃ t, Runs a (connectLog (buffers a)) s t ∧ Control a (original a) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 39 ∧
      t.regs.rdi = a.b.conn a.x ∧
      t.regs.rsi = a.b.conn a.x + 2216 ∧
      t.regs.rdx = frameBase a.b + 8 := by
  obtain ⟨view,spill⟩ := c.saving.done
  have input := e.geometry.zeroWord
  have fit : a.b.request.toNat + 8 ≤ 2^64 := subvalid e.geometry.event input.hit
  have read : wordAt (bytes s.mem) a.b.request = BitVec.ofNat 64 a.x.conn :=
    input.read e.geometry e.input (fun v h => view v (.inl h))
  have state : s.regs.rdi = (buffers a).state := Eq.trans (congrArg (·.rdi) c.regs) e.state
  have req : s.regs.rsi = (buffers a).request := Eq.trans (congrArg (·.rsi) c.regs) e.request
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
  let u6 := op4889fb u5
  have r5 := site5 e p5
  have p6 : At a u6 13 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u5.rip + 3 = _
    rw [p5.pc,BitVec.add_assoc]
    rfl
  let u7 := op4889f5 u6
  have r6 := site6 e p6
  have p7 : At a u7 16 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u6.rip + 3 = _
    rw [p6.pc,BitVec.add_assoc]
    rfl
  let u8 := op4c8b6500 u7
  have r7 := site7 e p7
  have p8 : At a u8 20 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u7.rip + 4 = _
    rw [p7.pc,BitVec.add_assoc]
    rfl
  let u9 := op4901dc u8
  have r8 := site8 e p8
  have p9 : At a u9 23 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u8.rip + 3 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl
  let u10 := op4c89e7 u9
  have r9 := site9 e p9
  have p10 : At a u10 26 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u9.rip + 3 = _
    rw [p9.pc,BitVec.add_assoc]
    rfl
  let u11 := op498db424a8080000 u10
  have r10 := site10 e p10
  have p11 : At a u11 34 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u10.rip + 8 = _
    rw [p10.pc,BitVec.add_assoc]
    rfl
  let u12 := op488d542408 u11
  have r11 := site11 e p11
  have p12 : At a u12 39 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u11.rip + 5 = _
    rw [p11.pc,BitVec.add_assoc]
    rfl
  have conn : u9.regs.r12 = a.b.conn a.x := by
    change s.mem.readSize .q (s.regs.rsi + 0) + s.regs.rdi = _
    rw [state,req,show (buffers a).request + 0 = (buffers a).request by bv_omega,read_word _ _ fit,read,BitVec.add_comm]
    rfl
  have addr : u7.regs.rbp = (buffers a).request := req
  refine ⟨u12,?_,⟨p12.frame,view,spill,p12.live,c.ambient,
      ⟨congrArg (·.r14) c.regs,congrArg (·.r15) c.regs⟩,
      sp,state,req,conn⟩,p12.pc,conn,congrArg (· + 2216) conn,congrArg (· + 8) sp⟩
  have run := (((((((r4.append r5).append r6).append r7).append r8).append r9).append r10).append r11)
  simp only [observe,p4.pc,p5.pc,p6.pc,p7.pc,p8.pc,p9.pc,p10.pc,p11.pc,Ea.addr,Ea.offset,Regs.get,addr,List.cons_append,List.nil_append,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false] at run
  exact run

end Quic.RecordSent.X86_64
