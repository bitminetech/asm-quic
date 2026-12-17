import Proofs.QuicConnFreeX86Push
import Proofs.QuicConnFreeX86Fetch
import Proofs.QuicConnFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.X86_64

open X86
open Quic.Baseline Quic.ConnFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem connect (e : Loaded load a) (c : Pushed a s 0 10) :
    ∃ t, Runs a ((openLog (buffers a)).drop 6) s t ∧ Control a (original a) t ∧ t.rip = position (buffers a) .tls := by
  obtain ⟨view,spill⟩ := c.saving.done
  have off : s.regs.rsi = (buffers a).offset := congrArg (·.rsi) c.regs
  have st : s.regs.rdi = (buffers a).state := congrArg (·.rdi) c.regs
  have stack : s.regs.rsp - 72 = frameBase (buffers a) := by
    rw [c.sp]; unfold frameBase; bv_omega
  have input : s.mem.readSize .q (s.regs.rsi+0) = BitVec.ofNat 64 a.input.layout.conn := by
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
  let u9 := op488b1e u8
  have r8 := site8 e p8
  have p9 : At a u9 20 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u8.rip + 3 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl
  let u10 := op4c01fb u9
  have r9 := site9 e p9
  have p10 : At a u10 23 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u9.rip + 3 = _
    rw [p9.pc,BitVec.add_assoc]
    rfl
  have conn : u10.regs.rbx = ptr (buffers a) a.input.layout.conn := by
    change s.mem.readSize .q (s.regs.rsi+0) + s.regs.rdi = _
    rw [st,input,BitVec.add_comm]
    rfl
  refine ⟨u10,?_,⟨p10.frame,view,spill,p10.live,c.ambient,stack,st,conn⟩,p10.pc⟩
  have path := ((r6.append r7).append r8).append r9
  have arg : u8.regs.rsi = (buffers a).offset := off
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at path
  simp only [p6.pc,p7.pc,p8.pc,p9.pc,arg] at path
  exact path

theorem enter (e : Loaded load a) :
    ∃ t, Runs a (openLog (buffers a)) a.initial t ∧ Control a (original a) t ∧ t.rip = position (buffers a) .tls := by
  obtain ⟨u,path,c⟩ := push_all e
  obtain ⟨t,tail,control,atTls⟩ := connect e c
  exact ⟨t,by simpa only [List.take_append_drop] using path.append tail,control,atTls⟩

end Quic.ConnFree.X86_64
