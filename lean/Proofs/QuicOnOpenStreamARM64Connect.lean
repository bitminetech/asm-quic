import Proofs.QuicOnOpenStreamARM64Push

namespace Quic.OnOpenStream.ARM64

open Arm64
open Quic.Baseline Quic.OnOpenStream.Registered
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
    s.regs.read 31 = a.initial.regs.read 31
  sp : s.sp = frameBase (buffers a)
  state : reg s 20 = (buffers a).state
  actions : reg s 21 = (buffers a).actions
  event : reg s 23 = (buffers a).event

variable {m : Bytes}

theorem Control.atPC (c : Control a m s) {off : Nat}
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 off) : At a s off :=
  ⟨pc,c.live,c.frame⟩

def connectLog (p : Buffers) : List Event :=
  [⟨p.entry + 20, 4, []⟩,
   ⟨p.entry + 24, 4, []⟩,
   ⟨p.entry + 28, 4, []⟩,
   ⟨p.entry + 32, 4, []⟩,
   ⟨p.entry + 36, 4, []⟩,
   ⟨p.entry + 40, 4, []⟩]

theorem connect (e : Loaded load a) (c : Pushed a s 8 20) :
    ∃ t, Runs a (connectLog (buffers a)) s t ∧ Control a (original a) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 44 ∧
      reg t 0 = (buffers a).state ∧ reg t 1 = (buffers a).event + 16 ∧
      reg t 2 = frameBase (buffers a) + 64 := by
  obtain ⟨view,spill⟩ := c.saving.done
  have event : reg s 0 = (buffers a).event := Eq.trans (c.kept 0 (by decide)) e.event
  have state : reg s 1 = (buffers a).state := Eq.trans (c.kept 1 (by decide)) e.state
  have actions : reg s 2 = (buffers a).actions := Eq.trans (c.kept 2 (by decide)) e.actions
  have p5 := c.atPC
  let u6 := opaa0003f7 s
  have r5 := site5 e p5
  have p6 : At a u6 24 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change s.pc + 4 = _
    rw [p5.pc,BitVec.add_assoc]
    rfl
  let u7 := opaa0103f4 u6
  have r6 := site6 e p6
  have p7 : At a u7 28 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u6.pc + 4 = _
    rw [p6.pc,BitVec.add_assoc]
    rfl
  let u8 := opaa0203f5 u7
  have r7 := site7 e p7
  have p8 : At a u8 32 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u7.pc + 4 = _
    rw [p7.pc,BitVec.add_assoc]
    rfl
  let u9 := op91004001 u8
  have r8 := site8 e p8
  have p9 : At a u9 36 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u8.pc + 4 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl
  let u10 := opaa1403e0 u9
  have r9 := site9 e p9
  have p10 : At a u10 40 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u9.pc + 4 = _
    rw [p9.pc,BitVec.add_assoc]
    rfl
  let u11 := op910103e2 u10
  have r10 := site10 e p10
  have p11 : At a u11 44 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u10.pc + 4 = _
    rw [p10.pc,BitVec.add_assoc]
    rfl
  exact ⟨u11,(((((r5.append r6).append r7).append r8).append r9).append r10),
    ⟨p11.frame,view,spill,p11.live,c.vector,c.thread,c.fpsr,
      ⟨c.kept 18 (by decide),c.kept 25 (by decide),c.kept 26 (by decide),c.kept 27 (by decide),c.kept 28 (by decide),c.kept 31 (by decide)⟩,
      c.sp,state,actions,event⟩,p11.pc,state,congrArg (· + 16) event,congrArg (· + 64) c.sp⟩

end Quic.OnOpenStream.ARM64
