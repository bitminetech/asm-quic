import Proofs.QuicOnOpenStreamX86Push

namespace Quic.OnOpenStream.X86_64

open X86
open Quic.Baseline Quic.OnOpenStream.Registered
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
  reserved : s.regs.r12 = a.initial.regs.r12 ∧
    s.regs.r13 = a.initial.regs.r13 ∧
    s.regs.r14 = a.initial.regs.r14 ∧
    s.regs.r15 = a.initial.regs.r15
  sp : s.regs.rsp = frameBase (buffers a)
  state : s.regs.rbx = (buffers a).state
  actions : s.regs.rbp = (buffers a).actions
  event : wordAt (bytes s.mem) (frameBase (buffers a)) = (buffers a).event

variable {m : Bytes}

theorem Control.atPC (c : Control a m s) {off : Nat}
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 off) : At a s off :=
  ⟨pc,c.live,c.frame⟩

def connectLog (p : Buffers) : List Event :=
  [⟨p.entry + 2, 4, []⟩,
   ⟨p.entry + 6, 4, [(.write,frameBase p,8)]⟩,
   ⟨p.entry + 10, 3, []⟩,
   ⟨p.entry + 13, 3, []⟩,
   ⟨p.entry + 16, 4, []⟩,
   ⟨p.entry + 20, 3, []⟩,
   ⟨p.entry + 23, 5, []⟩]

theorem connect (e : Loaded load a) (c : Pushed a s 0 2) :
    ∃ t, Runs a (connectLog (buffers a)) s t ∧ Control a (original a) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 28 ∧
      t.regs.rdi = (buffers a).state ∧ t.regs.rsi = (buffers a).event + 16 ∧
      t.regs.rdx = frameBase (buffers a) + 8 := by
  obtain ⟨view,spill⟩ := c.saving.done
  have event : s.regs.rdi = (buffers a).event := Eq.trans (congrArg (·.rdi) c.regs) e.event
  have state : s.regs.rsi = (buffers a).state := Eq.trans (congrArg (·.rsi) c.regs) e.state
  have actions : s.regs.rdx = (buffers a).actions := Eq.trans (congrArg (·.rdx) c.regs) e.actions
  have p2 := c.atPC
  let u3 : Cpu := {s with regs := {s.regs with rsp := s.regs.rsp-72}, flags := Flags.sub .q s.regs.rsp 72 s.flags, rip := s.rip+4}
  have r2 := site2 e p2
  have p3 : At a u3 6 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change s.rip + 4 = _
    rw [p2.pc,BitVec.add_assoc]
    rfl
  let u4 : Cpu := {u3 with mem := u3.mem.writeSize .q (u3.regs.rsp+0) u3.regs.rdi, rip := u3.rip+4}
  have r3 := site3 e p3
  have sp : u3.regs.rsp = frameBase (buffers a) := by
    change s.regs.rsp - 72 = _
    rw [c.sp,frameBase]
    bv_omega
  have addr : u3.regs.rsp + 0 = frameBase (buffers a) := by rw [sp]; bv_omega
  have cell : Cell os.profile (buffers a) (frameBase (buffers a)) :=
    e.geometry.cell (d := 0) (by rw [frame_eq _ os,BitVec.add_zero])
      (by cases os <;> decide) (by decide)
  obtain ⟨frame,mem⟩ := store_at e c.atPC.frame (t := u4) (w := (buffers a).event)
    (.inr cell.write) (by rw [← addr,← event])
  have kept : Spill (saveBase (buffers a)) (saved a) (bytes u4.mem) := by
    rw [mem]
    intro j hj
    rw [wordPreserved]
    · exact spill j hj
    rw [save_address e _ hj]
    have above : (saveBase (buffers a)).toNat = (frameBase (buffers a)).toNat + 72 := by
      have := e.geometry.fp_nat
      have lo := e.geometry.below
      have size : Registered.frame os.profile = 88 := by cases os <;> rfl
      unfold writable at lo
      unfold saveBase
      rw [frame_eq _ os]
      simp only [buffers, BitVec.toNat_add, show (72 : Address).toNat = 72 by rfl]
      omega
    omega
  have p4 : At a u4 10 := by
    refine ⟨?_,c.atPC.live,frame⟩
    change u3.rip + 4 = _
    rw [p3.pc,BitVec.add_assoc]
    rfl
  let u5 : Cpu := {u4 with regs := {u4.regs with rbx := u4.regs.rsi}, rip := u4.rip+3}
  have r4 := site4 e p4
  have p5 : At a u5 13 := by
    refine ⟨?_,c.atPC.live,frame⟩
    change u4.rip + 3 = _
    rw [p4.pc,BitVec.add_assoc]
    rfl
  let u6 : Cpu := {u5 with regs := {u5.regs with rbp := u5.regs.rdx}, rip := u5.rip+3}
  have r5 := site5 e p5
  have p6 : At a u6 16 := by
    refine ⟨?_,c.atPC.live,frame⟩
    change u5.rip + 3 = _
    rw [p5.pc,BitVec.add_assoc]
    rfl
  let u7 : Cpu := {u6 with regs := {u6.regs with rsi := u6.regs.rdi + 16}, rip := u6.rip+4}
  have r6 := site6 e p6
  have p7 : At a u7 20 := by
    refine ⟨?_,c.atPC.live,frame⟩
    change u6.rip + 4 = _
    rw [p6.pc,BitVec.add_assoc]
    rfl
  let u8 : Cpu := {u7 with regs := {u7.regs with rdi := u7.regs.rbx}, rip := u7.rip+3}
  have r7 := site7 e p7
  have p8 : At a u8 23 := by
    refine ⟨?_,c.atPC.live,frame⟩
    change u7.rip + 3 = _
    rw [p7.pc,BitVec.add_assoc]
    rfl
  let u9 : Cpu := {u8 with regs := {u8.regs with rdx := u8.regs.rsp + 8}, rip := u8.rip+5}
  have r8 := site8 e p8
  have p9 : At a u9 28 := by
    refine ⟨?_,c.atPC.live,frame⟩
    change u8.rip + 5 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl
  have newView : View (buffers a) (bytes u4.mem) (original a) := by
    rw [mem]; exact view.stack e.geometry cell.read _
  have stored : wordAt (bytes u4.mem) (frameBase (buffers a)) = (buffers a).event := by
    rw [mem]; exact wordWritten _ _ _
  refine ⟨u9,?_,⟨frame,newView,kept,p9.live,c.ambient,
    ⟨congrArg (·.r12) c.regs,congrArg (·.r13) c.regs,congrArg (·.r14) c.regs,congrArg (·.r15) c.regs⟩,
    sp,state,actions,stored⟩,p9.pc,state,congrArg (· + 16) event,congrArg (· + 8) sp⟩
  have run := ((((((r2.append r3).append r4).append r5).append r6).append r7).append r8)
  simp only [observe,List.cons_append,List.nil_append,p2.pc,p3.pc,p4.pc,p5.pc,p6.pc,p7.pc,p8.pc] at run
  simp [Ea.addr,Ea.offset,Regs.get,Size.bytes,sp] at run
  exact run

end Quic.OnOpenStream.X86_64
