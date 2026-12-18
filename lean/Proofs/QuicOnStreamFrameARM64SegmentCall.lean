import Proofs.QuicOnStreamFrameARM64Pack

namespace Quic.OnStreamFrame.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem segment_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 192 + 48 = (buffers a).segmentEntry := by
  have h := call_target e e.link.segment 240 (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.segment.symm

structure Inserting (a : Invocation os) (m : Bytes) (s : State) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.status = .Running
  vector : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  reserved : s.regs.read 18 = a.initial.regs.read 18 ∧
    reg s 31 = reg a.initial 31
  sp : s.sp = a.b.childSP os.profile
  pc : s.pc = a.b.segmentEntry
  link : reg s 30 = a.b.segmentResume os.profile
  state : reg s 0 = a.b.state
  args : reg s 1 = a.b.args os.profile
  data : reg s 2 = a.b.data
  output : reg s 3 = a.b.output
  slot : wordAt (bytes s.mem) (a.b.output+8) = selected a.input
  packed : Packed a.input os.profile (bytes s.mem)

def segmentCallLog (p : Buffers) : List Event :=
  [⟨p.entry + 176, 4, []⟩,
   ⟨p.entry + 180, 4, []⟩,
   ⟨p.entry + 184, 4, []⟩,
   ⟨p.entry + 188, 4, []⟩,
   ⟨p.entry + 192, 4, []⟩]

theorem segmentCall {m : Bytes} (e : Loaded load a) (k : PackedState a m s) :
    ∃ t, Runs a (segmentCallLog (buffers a)) s t ∧ Inserting a m t := by
  have c := k.base
  have p44 := c.atPC (off := 176) k.pc
  let u45 := opaa1303e0 s
  have r44 := site44 e p44
  have p45 : At a u45 180 := by
    refine ⟨?_,p44.live,p44.frame⟩
    change s.pc + 4 = _
    rw [p44.pc,BitVec.add_assoc]
    rfl
  let u46 := op910183e1 u45
  have r45 := site45 e p45
  have p46 : At a u46 184 := by
    refine ⟨?_,p45.live,p45.frame⟩
    change u45.pc + 4 = _
    rw [p45.pc,BitVec.add_assoc]
    rfl
  let u47 := opaa1503e2 u46
  have r46 := site46 e p46
  have p47 : At a u47 188 := by
    refine ⟨?_,p46.live,p46.frame⟩
    change u46.pc + 4 = _
    rw [p46.pc,BitVec.add_assoc]
    rfl
  let u48 := opaa1603e3 u47
  have r47 := site47 e p47
  have p48 : At a u48 192 := by
    refine ⟨?_,p47.live,p47.frame⟩
    change u47.pc + 4 = _
    rw [p47.pc,BitVec.add_assoc]
    rfl
  have run := r44.append (r45.append (r46.append (r47)))
  let t := op9400000c u48
  have call := site48 e p48
  have target : t.pc = a.b.segmentEntry := by
    unfold t op9400000c; dsimp only
    rw [p48.pc]; exact segment_target e
  have resume : u48.pc + 4 = a.b.segmentResume os.profile := by
    rw [p48.pc,BitVec.add_assoc]
    cases os <;> rfl
  have path := run.append call

  have args : reg t 1 = a.b.args os.profile := by
    change s.sp + 96 = _
    rw [c.sp]; cases os <;> rfl
  refine ⟨t,?_,c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,
    c.sp.trans (child_stack a),target,resume,k.state,args,k.payload,k.output,k.slot,k.args⟩
  simp only [observe,List.cons_append,List.nil_append] at path
  exact path

end Quic.OnStreamFrame.ARM64
