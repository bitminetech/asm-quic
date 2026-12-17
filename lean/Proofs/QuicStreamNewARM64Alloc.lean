import Proofs.QuicStreamNewARM64Call

namespace Quic.StreamNew.ARM64

open Arm64
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

def allocLog (p : Buffers) : List Event :=
  [⟨p.entry + 60, 4, []⟩,
   ⟨p.entry + 64, 4, []⟩,
   ⟨p.entry + 68, 4, []⟩]

structure AllocCall (a : Invocation os) (s : State) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) (original a)
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.status = .Running
  vector : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  reserved : reg s 18 = reg a.initial 18 ∧ s.regs.read 31 = a.initial.regs.read 31
  sp : s.sp = (buffers a).stackBase os.profile
  state : reg s 27 = (buffers a).state
  pc : s.pc = (buffers a).allocEntry
  req : reg s 21 = (buffers a).offset
  base : reg s 22 = ptr (buffers a) a.input.layout.base.table
  a0 : reg s 0 = ptr (buffers a) a.input.layout.base.table
  a1 : reg s 1 = (buffers a).state + 936
  a2 : reg s 2 = inputCell (buffers a)
  a3 : reg s 3 = outputCell (buffers a)
  link : reg s 30 = resume os.profile (buffers a) (allocOff os.profile)
  stride : wordAt (bytes s.mem) (inputCell (buffers a)) = 352#64

theorem call_alloc (e : Loaded load a) (h : Staged a (original a) s 60 352#64)
    (req : reg s 21 = (buffers a).offset)
    (base : reg s 22 = ptr (buffers a) a.input.layout.base.table)
    (a0 : reg s 0 = ptr (buffers a) a.input.layout.base.table)
    (a1 : reg s 1 = (buffers a).state + 936) :
    ∃ t, Runs a (allocLog (buffers a)) s t ∧ AllocCall a t := by
  let c := h.control
  have p15 : At a s 60 := c.atPC h.pc
  let u16 := op910183e2 s
  have r15 := site15 e p15
  have p16 : At a u16 64 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p15.pc,BitVec.add_assoc]
    rfl
  let u17 := op9101a3e3 u16
  have r16 := site16 e p16
  have p17 : At a u17 68 := by
    refine ⟨?_,c.live,c.frame⟩
    change u16.pc + 4 = _
    rw [p16.pc,BitVec.add_assoc]
    rfl
  let u18 := op97ffd49b u17
  have r17 := site17 e p17
  have dest : u18.pc = (buffers a).allocEntry := by
    change u17.pc + (-44436) = _
    rw [p17.pc]; exact alloc_target e
  have lr : reg u18 30 = resume os.profile (buffers a) (allocOff os.profile) := by
    change u17.pc + 4 = _
    rw [p17.pc,BitVec.add_assoc]
    cases os <;> rfl
  have sp : u18.sp = (buffers a).stackBase os.profile := by
    change s.sp = _
    rw [c.sp]
    cases os <;> rfl
  exact ⟨u18,((r15.append r16).append r17),⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,
    c.reserved,sp,c.state,dest,req,base,a0,a1,congrArg (· + 96) c.sp,congrArg (· + 104) c.sp,lr,h.arg⟩⟩

end Quic.StreamNew.ARM64
