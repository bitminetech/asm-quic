import Proofs.QuicFrameCloseARM64Push

namespace Quic.FrameClose.ARM64

open Arm64
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

structure Control (a : Invocation os) (m : Bytes) (s : State) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.status = .Running
  vector : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  reserved : s.regs.read 18 = a.initial.regs.read 18 ∧
    s.regs.read 25 = a.initial.regs.read 25 ∧
    s.regs.read 26 = a.initial.regs.read 26 ∧
    s.regs.read 27 = a.initial.regs.read 27 ∧
    s.regs.read 28 = a.initial.regs.read 28 ∧
    reg s 31 = reg a.initial 31
  sp : s.sp = frameBase (buffers a)
  state : reg s 19 = (buffers a).state
  now : reg s 20 = (buffers a).now
  request : reg s 21 = a.b.request

variable {m : Bytes}

theorem Control.atPC (c : Control a m s) {off : Nat}
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 off) : At a s off :=
  ⟨pc,c.live,c.frame⟩

def connectLog (p : Buffers) : List Event :=
  [⟨p.entry + 20, 4, []⟩,
   ⟨p.entry + 24, 4, []⟩,
   ⟨p.entry + 28, 4, []⟩,
   ⟨p.entry + 32, 4, []⟩]

theorem connect (e : Loaded load a) (c : Pushed a s 8 20) :
    ∃ t, Runs a (connectLog (buffers a)) s t ∧ Control a (original a) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 36 ∧
      reg t 0 = a.b.packet ∧
      reg t 1 = a.b.request ∧
      reg t 2 = frameBase a.b + 64 := by
  obtain ⟨view,spill⟩ := c.saving.done
  have packet : reg s 0 = (buffers a).packet := Eq.trans (c.kept 0 (by decide)) e.packet
  have request : reg s 1 = (buffers a).request := Eq.trans (c.kept 1 (by decide)) e.request
  have state : reg s 2 = (buffers a).state := Eq.trans (c.kept 2 (by decide)) e.state
  have now : reg s 3 = (buffers a).now := Eq.trans (c.kept 3 (by decide)) e.clock
  have sp := c.sp
  have p5 := c.atPC
  let u6 := opaa0203f3 s
  have r5 := site5 e p5
  have p6 : At a u6 24 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change s.pc + 4 = _
    rw [p5.pc,BitVec.add_assoc]
    rfl
  let u7 := opaa0303f4 u6
  have r6 := site6 e p6
  have p7 : At a u7 28 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u6.pc + 4 = _
    rw [p6.pc,BitVec.add_assoc]
    rfl
  let u8 := opaa0103f5 u7
  have r7 := site7 e p7
  have p8 : At a u8 32 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u7.pc + 4 = _
    rw [p7.pc,BitVec.add_assoc]
    rfl
  let u9 := op910103e2 u8
  have r8 := site8 e p8
  have p9 : At a u9 36 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u8.pc + 4 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl
  refine ⟨u9,?_,⟨p9.frame,view,spill,p9.live,c.vector,c.thread,c.fpsr,
      ⟨c.kept 18 (by decide),c.kept 25 (by decide),c.kept 26 (by decide),c.kept 27 (by decide),c.kept 28 (by decide),rfl⟩,
      sp,state,now,request⟩,p9.pc,packet,request,congrArg (· + 64) sp⟩
  have run := (((r5.append r6).append r7).append r8)
  simp only [observe,List.cons_append,List.nil_append] at run
  exact run

end Quic.FrameClose.ARM64
