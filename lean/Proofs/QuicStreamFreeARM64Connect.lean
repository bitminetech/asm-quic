import Proofs.QuicStreamFreeARM64Held
import Proofs.QuicStreamFreeARM64Fetch
import Proofs.QuicStreamFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.ARM64

open Arm64
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

structure AtConn (a : Invocation os) (s : State) : Prop extends Held a (original a) s where
  pc : s.pc = a.calls.conn.actualEntry
  link : reg s 30 = a.calls.conn.actualCall + 4
  stack : s.sp = frameBase (buffers a)
  table : reg s 0 = (ptr (buffers a) 912)
  owner : reg s 1 = (ptr (buffers a) (a.input.layout.stream + 8))
  out : reg s 2 = (outputCell (buffers a))

theorem conn_site (e : Loaded load a) :
    a.calls.conn.actualCall = (buffers a).entry + BitVec.ofNat 64 52 := by
  rw [e.link.connPC e.incoming.1]
  have eq : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [eq]
  cases os <;> rfl

theorem connect (e : Loaded load a) (c : Pushed a s 12 28) :
    ∃ t, Runs a ((openLog (buffers a)).drop 7) s t ∧ AtConn a t := by
  obtain ⟨view,spill⟩ := c.saving.done
  have off : reg s 1 = (buffers a).offset := c.kept 1 (by decide)
  have st : reg s 0 = (buffers a).state := c.kept 0 (by decide)
  have input : s.mem.read64 (reg s 1 + 0) = BitVec.ofNat 64 a.input.layout.stream := by
    simp only [off,show (buffers a).offset + 0 = (buffers a).offset by simp]; exact offset_input e c.atPC.frame
  have p7 : At a s 28 := c.atPC
  let u8 := opaa0003fb s
  have r7 := site7 e p7
  have p8 : At a u8 32 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change s.pc + 4 = _
    rw [p7.pc,BitVec.add_assoc]
    rfl
  let u9 := opf9400034 u8
  have r8 := site8 e p8 (by
    change s.mem.canRead (reg s 1 + 0) 8 = true
    simp only [off,show (buffers a).offset + 0 = (buffers a).offset by simp]
    exact p7.frame.read e _ _ (.inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)))
  have p9 : At a u9 36 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u8.pc + 4 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl
  let u10 := op8b140374 u9
  have r9 := site9 e p9
  have p10 : At a u10 40 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u9.pc + 4 = _
    rw [p9.pc,BitVec.add_assoc]
    rfl
  let u11 := op91002281 u10
  have r10 := site10 e p10
  have p11 : At a u11 44 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u10.pc + 4 = _
    rw [p10.pc,BitVec.add_assoc]
    rfl
  let u12 := op910e4360 u11
  have r11 := site11 e p11
  have p12 : At a u12 48 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u11.pc + 4 = _
    rw [p11.pc,BitVec.add_assoc]
    rfl
  let u13 := op9101a3e2 u12
  have r12 := site12 e p12
  have p13 : At a u13 52 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u12.pc + 4 = _
    rw [p12.pc,BitVec.add_assoc]
    rfl
  let u14 := op97ffd43f u13
  have r13 := site13 e p13
  have stream : reg u10 20 = ptr (buffers a) a.input.layout.stream := by
    change reg s 0 + s.mem.read64 (reg s 1+0) = _
    rw [st,input]
    rfl
  refine ⟨u14,?_,⟨p7.frame,view,spill,p7.live,c.vector,c.thread,c.fpsr,
    ⟨c.kept 18 (by decide),c.kept 31 (by decide)⟩,st,stream⟩,?_,?_,c.sp,?_,?_,?_⟩
  · have path := ((((((r7.append r8).append r9).append r10).append r11).append r12).append r13)
    have arg : reg u8 1 = (buffers a).offset := off
    simp only [observe,arg,List.cons_append,List.nil_append] at path
    exact path
  · change u13.pc + (-44804) = _
    rw [p13.pc]
    exact conn_target e
  · change u13.pc + 4 = _
    rw [p13.pc,conn_site e]
  · change reg s 0 + 912 = _
    rw [st]; rfl
  · change reg u10 20 + 8 = _
    rw [stream]
    exact ptr_add _ _ 8
  · exact congrArg (·+104) c.sp

end Quic.StreamFree.ARM64
