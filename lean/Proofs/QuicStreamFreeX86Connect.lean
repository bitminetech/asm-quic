import Proofs.QuicStreamFreeX86Held
import Proofs.QuicStreamFreeX86Fetch
import Proofs.QuicStreamFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.X86_64

open X86
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

structure AtConn (a : Invocation os) (s : Cpu) : Prop extends Held a (original a) s where
  pc : s.rip = a.calls.conn.actualEntry
  link : s.mem.readSize .q s.regs.rsp = a.calls.conn.actualCall + 5
  stack : s.regs.rsp = (buffers a).sp - 128
  table : s.regs.rdi = (ptr (buffers a) 912)
  owner : s.regs.rsi = (ptr (buffers a) (a.input.layout.stream + 8))
  out : s.regs.rdx = (outputCell (buffers a))

theorem conn_site (e : Loaded load a) :
    a.calls.conn.actualCall = (buffers a).entry + BitVec.ofNat 64 43 := by
  rw [e.link.connPC e.incoming.1]
  have eq : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [eq]
  cases os <;> rfl

theorem connect (e : Loaded load a) (c : Pushed a s 0 10) :
    ∃ t, Runs a ((openLog (buffers a)).drop 6) s t ∧ AtConn a t := by
  obtain ⟨view,spill⟩ := c.saving.done
  have off : s.regs.rsi = (buffers a).offset := congrArg (·.rsi) c.regs
  have st : s.regs.rdi = (buffers a).state := congrArg (·.rdi) c.regs
  have stack : s.regs.rsp - 72 = frameBase (buffers a) := by
    rw [c.sp]; unfold frameBase; bv_omega
  have input : s.mem.readSize .q (s.regs.rsi+0) = BitVec.ofNat 64 a.input.layout.stream := by
    simp only [off,show (buffers a).offset + 0 = (buffers a).offset by simp]; exact offset_input e c.atPC.frame
  have p6 : At a s 10 := c.atPC
  let u7 := op4883ec48 s
  have r6 := site6 e p6
  have p7 : At a u7 14 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change s.rip + 4 = _
    rw [p6.pc,BitVec.add_assoc]
    rfl
  let u8 := op4989ff u7
  have r7 := site7 e p7
  have p8 : At a u8 17 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u7.rip + 3 = _
    rw [p7.pc,BitVec.add_assoc]
    rfl
  let u9 := op488b06 u8
  have r8 := site8 e p8
  have p9 : At a u9 20 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u8.rip + 3 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl
  let u10 := op498d2c07 u9
  have r9 := site9 e p9
  have p10 : At a u10 24 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u9.rip + 4 = _
    rw [p9.pc,BitVec.add_assoc]
    rfl
  let u11 := op4889ee u10
  have r10 := site10 e p10
  have p11 : At a u11 27 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u10.rip + 3 = _
    rw [p10.pc,BitVec.add_assoc]
    rfl
  let u12 := op4883c608 u11
  have r11 := site11 e p11
  have p12 : At a u12 31 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u11.rip + 4 = _
    rw [p11.pc,BitVec.add_assoc]
    rfl
  let u13 := op498dbf90030000 u12
  have r12 := site12 e p12
  have p13 : At a u13 38 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u12.rip + 7 = _
    rw [p12.pc,BitVec.add_assoc]
    rfl
  let u14 := op488d542428 u13
  have r13 := site13 e p13
  have p14 : At a u14 43 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u13.rip + 5 = _
    rw [p13.pc,BitVec.add_assoc]
    rfl
  let u15 := ope8304effff u14
  have target : u14.rip+5+(-45520) = (buffers a).connEntry := by
    rw [p14.pc]; exact conn_target e
  have r14 := site14 e p14 (by
    rw [target]
    have h := (e.codeExecutable _ (Part.member .conn _ _) _
      (e.geometry.site .conn (d := 0) (by rw [(sizes os (buffers a)).conn]; decide))).2
    simpa [Part.region,Buffers.conn] using h)
  have stream : u10.regs.rbp = ptr (buffers a) a.input.layout.stream := by
    change s.regs.rdi + s.mem.readSize .q (s.regs.rsi+0) = _
    rw [st,input]
    rfl
  have held : Held a (original a) u14 :=
    ⟨p6.frame,view,spill,p6.live,c.ambient,st,stream⟩
  obtain ⟨post,sp,link,_⟩ := held.push_link e stack (u14.rip+5+(-45520))
  refine ⟨u15,?_,post,target,?_,sp,?_,?_,?_⟩
  · have path := ((((((((r6.append r7).append r8).append r9).append r10).append r11).append r12).append r13).append r14)
    have arg : u8.regs.rsi = (buffers a).offset := off
    have callsp : u14.regs.rsp-8#64 = (buffers a).sp - 128 := sp
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at path
    simp only [p6.pc,p7.pc,p8.pc,p9.pc,p10.pc,p11.pc,p12.pc,p13.pc,p14.pc,arg,callsp] at path
    exact path
  · exact link.trans (by rw [p14.pc,conn_site e])
  · change s.regs.rdi + 912 = _
    rw [st]; rfl
  · change u10.regs.rbp + 8 = _
    rw [stream]
    exact ptr_add _ _ 8
  · exact congrArg (·+40) stack

end Quic.StreamFree.X86_64
