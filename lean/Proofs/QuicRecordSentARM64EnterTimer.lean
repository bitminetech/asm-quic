import Proofs.QuicRecordSentARM64TimeSpace

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def sentArena (a : Invocation os) := placed a.b (original a) a.x.sent

structure TimerReady (a : Invocation os) (s : State) : Prop where
  held : Held a (sentArena a) s
  pc : s.pc = a.b.timer
  link : reg s 30 = a.b.entry + 232
  input : reg s 0 = a.b.conn a.x
  output : reg s 1 = a.b.state + 208

def timerLog (p : Buffers) : List Event :=
  [⟨p.entry + 228, 4, []⟩]

theorem enter_timer (e : Loaded load a) (c : Control a (sentArena a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 228)
    (state : reg s 0 = a.b.conn a.x)
    (output : reg s 1 = a.b.state + 208) :
    ∃ t, Runs a (timerLog a.b) s t ∧ TimerReady a t := by
  let t := op94000337 s
  refine ⟨t,site57 e (c.atPC pc),
    ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,
      c.sp,c.state,c.request,c.conn⟩,?_,?_,state,output⟩
  · change s.pc + (3292) = _
    rw [pc]
    exact timer_target e
  · change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]
    rfl

def timerSetupLog (p : Buffers) : List Event :=
  [⟨p.entry + 220, 4, []⟩,
   ⟨p.entry + 224, 4, []⟩]

theorem timerSetup (e : Loaded load a) (c : Control a (sentArena a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 220) :
    ∃ t, Runs a (timerSetupLog a.b) s t ∧ Control a (sentArena a) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 228 ∧ reg t 0 = a.b.conn a.x ∧ reg t 1 = a.b.state + 208 := by
  have p55 := c.atPC (off := 220) pc
  let u56 := opaa1503e0 s
  have r55 := site55 e p55
  have p56 : At a u56 224 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p55.pc,BitVec.add_assoc]
    rfl
  let u57 := op91034261 u56
  have r56 := site56 e p56
  have p57 : At a u57 228 := by
    refine ⟨?_,c.live,c.frame⟩
    change u56.pc + 4 = _
    rw [p56.pc,BitVec.add_assoc]
    rfl
  refine ⟨u57,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.request,c.conn⟩,p57.pc,c.conn,congrArg (· + 208) c.state⟩
  have run := (r55.append r56)
  simp only [observe,pc,List.cons_append,List.nil_append] at run
  exact run

end Quic.RecordSent.ARM64
