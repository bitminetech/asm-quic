import Proofs.QuicRecordSentX86TimeSpace

namespace Quic.RecordSent.X86_64

open X86
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def sentArena (a : Invocation os) := placed a.b (original a) a.x.sent

structure TimerReady (a : Invocation os) (s : Cpu) : Prop where
  held : Held a (sentArena a) s
  pc : s.rip = a.b.timer
  link : s.mem.readSize .q (frameBase a.b - 8) = a.b.entry + 263
  input : s.regs.rdi = a.b.conn a.x
  output : s.regs.rsi = a.b.state + 208
  sp : s.regs.rsp = frameBase a.b - 8

def timerLog (p : Buffers) : List Event :=
  [⟨p.entry + 258, 5, [(.write,frameBase p - 8,8)]⟩]

theorem enter_timer (e : Loaded load a) (c : Control a (sentArena a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 258)
    (state : s.regs.rdi = a.b.conn a.x)
    (output : s.regs.rsi = a.b.state + 208) :
    ∃ t, Runs a (timerLog a.b) s t ∧ TimerReady a t := by
  let t := ope8190d0000 s
  have target : s.rip + 5 + (3353) = a.b.timer := by rw [pc]; exact timer_target e
  have run := site58 e (c.atPC pc) (by rw [target]; exact timer_canonical e)
  obtain ⟨frame,view,spill,link,_⟩ := nested_return e c (s.rip+5) (t := t) rfl
  refine ⟨t,?_,⟨frame,view,spill,c.live,c.ambient,c.reserved,c.state,c.request,c.conn⟩,
    target,?_,state,output,congrArg (· - 8) c.sp⟩
  · simp only [observe,pc,c.sp] at run
    exact run
  · rw [link,pc,BitVec.add_assoc]
    rfl

def timerSetupLog (p : Buffers) : List Event :=
  [⟨p.entry + 248, 3, []⟩,
   ⟨p.entry + 251, 7, []⟩]

theorem timerSetup (e : Loaded load a) (c : Control a (sentArena a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 248) :
    ∃ t, Runs a (timerSetupLog a.b) s t ∧ Control a (sentArena a) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 258 ∧ t.regs.rdi = a.b.conn a.x ∧ t.regs.rsi = a.b.state + 208 := by
  have p56 := c.atPC (off := 248) pc
  let u57 := op4c89e7 s
  have r56 := site56 e p56
  have p57 : At a u57 251 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 3 = _
    rw [p56.pc,BitVec.add_assoc]
    rfl
  let u58 := op488db3d0000000 u57
  have r57 := site57 e p57
  have p58 : At a u58 258 := by
    refine ⟨?_,c.live,c.frame⟩
    change u57.rip + 7 = _
    rw [p57.pc,BitVec.add_assoc]
    rfl
  refine ⟨u58,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.request,c.conn⟩,p58.pc,c.conn,congrArg (· + 208) c.state⟩
  have run := (r56.append r57)
  simp only [observe,p56.pc,p57.pc,Ea.addr,Ea.offset,Regs.get,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false,pc,List.cons_append,List.nil_append] at run
  exact run

end Quic.RecordSent.X86_64
