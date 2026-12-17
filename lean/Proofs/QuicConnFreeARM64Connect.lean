import Proofs.QuicConnFreeARM64Push
import Proofs.QuicConnFreeARM64Fetch
import Proofs.QuicConnFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.ARM64

open Arm64
open Quic.Baseline Quic.ConnFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem connect (e : Loaded load a) (c : Pushed a s 12 28) :
    ∃ t, Runs a ((openLog (buffers a)).drop 7) s t ∧ Control a (original a) t ∧ t.pc = position (buffers a) .tls := by
  obtain ⟨view,spill⟩ := c.saving.done
  have off : reg s 1 = (buffers a).offset := c.kept 1 (by decide)
  have st : reg s 0 = (buffers a).state := c.kept 0 (by decide)
  have input : s.mem.read64 (reg s 1 + 0) = BitVec.ofNat 64 a.input.layout.conn := by
    simp only [off,show (buffers a).offset + 0 = (buffers a).offset by simp]; exact offset_input e c.atPC.frame
  have p7 : At a s 28 := c.atPC
  let u8 := opaa0003fb s
  have r7 := site7 e p7
  have p8 : At a u8 32 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change s.pc + 4 = _
    rw [p7.pc,BitVec.add_assoc]
    rfl
  let u9 := opf9400033 u8
  have r8 := site8 e p8 (by
    change s.mem.canRead (reg s 1 + 0) 8 = true
    simp only [off,show (buffers a).offset + 0 = (buffers a).offset by simp]
    exact p7.frame.read e _ _ (.inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)))
  have p9 : At a u9 36 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u8.pc + 4 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl
  let u10 := op8b130373 u9
  have r9 := site9 e p9
  have p10 : At a u10 40 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u9.pc + 4 = _
    rw [p9.pc,BitVec.add_assoc]
    rfl
  have conn : reg u10 19 = ptr (buffers a) a.input.layout.conn := by
    change reg s 0 + s.mem.read64 (reg s 1+0) = _
    rw [st,input]
    rfl
  refine ⟨u10,?_,⟨p10.frame,view,spill,p10.live,c.vector,c.thread,c.fpsr,
    ⟨c.kept 18 (by decide),c.kept 31 (by decide)⟩,c.sp,st,conn⟩,p10.pc⟩
  have path := (r7.append r8).append r9
  have arg : reg u8 1 = (buffers a).offset := off
  simp only [observe,arg,List.cons_append,List.nil_append] at path
  exact path

theorem enter (e : Loaded load a) :
    ∃ t, Runs a (openLog (buffers a)) a.initial t ∧ Control a (original a) t ∧ t.pc = position (buffers a) .tls := by
  obtain ⟨u,path,c⟩ := push_all e
  obtain ⟨t,tail,control,atTls⟩ := connect e c
  exact ⟨t,by simpa only [List.take_append_drop] using path.append tail,control,atTls⟩

end Quic.ConnFree.ARM64
