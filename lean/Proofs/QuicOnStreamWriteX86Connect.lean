import Proofs.QuicOnStreamWriteX86Push

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline Quic.OnStreamWrite.Registered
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
  state : s.regs.r13 = (buffers a).state
  event : wordAt (bytes s.mem) (frameBase (buffers a)) = (buffers a).event

variable {m : Bytes}

theorem Control.atPC (c : Control a m s) {off : Nat}
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 off) : At a s off :=
  ⟨pc,c.live,c.frame⟩

def connectLog (p : Buffers) : List Event :=
  [⟨p.entry + 6, 4, []⟩,
   ⟨p.entry + 10, 3, []⟩,
   ⟨p.entry + 13, 4, [(.write,frameBase p,8)]⟩,
   ⟨p.entry + 17, 4, []⟩,
   ⟨p.entry + 21, 3, []⟩,
   ⟨p.entry + 24, 5, []⟩]

theorem connect (e : Loaded load a) (c : Pushed a s 0 6) :
    ∃ t, Runs a (connectLog (buffers a)) s t ∧ Control a (original a) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 29 ∧
      t.regs.rdi = (buffers a).state ∧ t.regs.rsi = (buffers a).event + 16 ∧
      t.regs.rdx = frameBase (buffers a) + 8 := by
  obtain ⟨view,spill⟩ := c.saving.done
  have event : s.regs.rdi = (buffers a).event := Eq.trans (congrArg (·.rdi) c.regs) e.event
  have state : s.regs.rsi = (buffers a).state := Eq.trans (congrArg (·.rsi) c.regs) e.state
  have p4 := c.atPC
  let u5 := op4883ec28 s
  have r4 := site4 e p4
  have p5 : At a u5 10 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change s.rip + 4 = _
    rw [p4.pc,BitVec.add_assoc]
    rfl
  let u6 := op4989f5 u5
  have r5 := site5 e p5
  have p6 : At a u6 13 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u5.rip + 3 = _
    rw [p5.pc,BitVec.add_assoc]
    rfl
  let u7 := op48893c24 u6
  have r6 := site6 e p6
  have sp : u6.regs.rsp = frameBase (buffers a) := by
    change s.regs.rsp - 40 = _
    rw [c.sp,frameBase]
    bv_omega
  have addr : u6.regs.rsp + 0 = frameBase (buffers a) := by rw [sp]; bv_omega
  have cell : Cell os.profile (buffers a) (frameBase (buffers a)) :=
    e.geometry.cell (d := 0) (by rw [frame_eq _ os,BitVec.add_zero])
      (by cases os <;> decide) (by decide)
  obtain ⟨frame,mem⟩ := store_at e c.atPC.frame (t := u7) (w := (buffers a).event)
    (.inr cell.write) (by rw [← addr,← event]; rfl)
  have kept : Spill (saveBase (buffers a)) (saved a) (bytes u7.mem) := by
    rw [mem]
    intro j hj
    rw [wordPreserved]
    · exact spill j hj
    rw [save_address e _ hj]
    have above : (saveBase (buffers a)).toNat = (frameBase (buffers a)).toNat + 40 := by
      have := e.geometry.fp_nat
      have lo := e.geometry.below
      have size : Registered.frame os.profile = 72 := by cases os <;> rfl
      unfold writable at lo
      unfold saveBase
      rw [frame_eq _ os]
      simp only [buffers, BitVec.toNat_add, show (40 : Address).toNat = 40 by rfl]
      omega
    omega
  have p7 : At a u7 17 := by
    refine ⟨?_,c.atPC.live,frame⟩
    change u6.rip + 4 = _
    rw [p6.pc,BitVec.add_assoc]
    rfl
  let u8 := op488d7710 u7
  have r7 := site7 e p7
  have p8 : At a u8 21 := by
    refine ⟨?_,c.atPC.live,frame⟩
    change u7.rip + 4 = _
    rw [p7.pc,BitVec.add_assoc]
    rfl
  let u9 := op4c89ef u8
  have r8 := site8 e p8
  have p9 : At a u9 24 := by
    refine ⟨?_,c.atPC.live,frame⟩
    change u8.rip + 3 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl
  let u10 := op488d542408 u9
  have r9 := site9 e p9
  have p10 : At a u10 29 := by
    refine ⟨?_,c.atPC.live,frame⟩
    change u9.rip + 5 = _
    rw [p9.pc,BitVec.add_assoc]
    rfl
  have newView : View (buffers a) (bytes u7.mem) (original a) := by
    rw [mem]; exact view.stack e.geometry cell.read _
  have stored : wordAt (bytes u7.mem) (frameBase (buffers a)) = (buffers a).event := by
    rw [mem]; exact wordWritten _ _ _
  refine ⟨u10,?_,⟨frame,newView,kept,p10.live,c.ambient,
    ⟨congrArg (·.r14) c.regs,congrArg (·.r15) c.regs⟩,
    sp,state,stored⟩,p10.pc,state,congrArg (· + 16) event,congrArg (· + 8) sp⟩
  have run := (((((r4.append r5).append r6).append r7).append r8).append r9)
  simp only [observe,List.cons_append,List.nil_append,p4.pc,p5.pc,p6.pc,p7.pc,p8.pc,p9.pc] at run
  simp [Ea.addr,Ea.offset,Regs.get,Size.bytes,sp] at run
  exact run

end Quic.OnStreamWrite.X86_64
