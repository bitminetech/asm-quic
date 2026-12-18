import Proofs.QuicOnStreamFrameX86Pack

namespace Quic.OnStreamFrame.X86_64

open X86
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem segment_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 199 + 5 + 36 = (buffers a).segmentEntry := by
  have h := call_target e e.link.segment 240 (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact h.trans e.located.segment.symm

theorem segment_canonical (e : Loaded load a) : canonical a.b.segmentEntry = true := by
  exact (e.executable _ ⟨body os.profile a.b .segment,
    List.getElem_mem _, body_entry os.profile a.b .segment⟩).2

structure Inserting (a : Invocation os) (m : Bytes) (s : Cpu) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.ms = none
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  sp : s.regs.rsp = a.b.childSP os.profile
  pc : s.rip = a.b.segmentEntry
  link : s.mem.readSize .q s.regs.rsp = a.b.segmentResume os.profile
  state : s.regs.rdi = a.b.state
  args : s.regs.rsi = a.b.args os.profile
  data : s.regs.rdx = a.b.data
  output : s.regs.rcx = a.b.output
  slot : wordAt (bytes s.mem) (a.b.output+8) = selected a.input
  packed : Packed a.input os.profile (bytes s.mem)

def segmentCallLog (p : Buffers) : List Event :=
  [⟨p.entry + 187, 3, []⟩,
   ⟨p.entry + 190, 3, []⟩,
   ⟨p.entry + 193, 3, []⟩,
   ⟨p.entry + 196, 3, []⟩,
   ⟨p.entry + 199, 5, [(.write, frameBase p - 8, 8)]⟩]

theorem segmentCall {m : Bytes} (e : Loaded load a) (k : PackedState a m s) :
    ∃ t, Runs a (segmentCallLog (buffers a)) s t ∧ Inserting a m t := by
  have c := k.base
  have p48 := c.atPC (off := 187) k.pc
  let u49 := op4c89ff s
  have r48 := site48 e p48
  have p49 : At a u49 190 := by
    refine ⟨?_,p48.live,p48.frame⟩
    change s.rip + 3 = _
    rw [p48.pc,BitVec.add_assoc]
    rfl
  let u50 := op4889e6 u49
  have r49 := site49 e p49
  have p50 : At a u50 193 := by
    refine ⟨?_,p49.live,p49.frame⟩
    change u49.rip + 3 = _
    rw [p49.pc,BitVec.add_assoc]
    rfl
  let u51 := op4c89ea u50
  have r50 := site50 e p50
  have p51 : At a u51 196 := by
    refine ⟨?_,p50.live,p50.frame⟩
    change u50.rip + 3 = _
    rw [p50.pc,BitVec.add_assoc]
    rfl
  let u52 := op4c89f1 u51
  have r51 := site51 e p51
  have p52 : At a u52 199 := by
    refine ⟨?_,p51.live,p51.frame⟩
    change u51.rip + 3 = _
    rw [p51.pc,BitVec.add_assoc]
    rfl
  have run := r48.append (r49.append (r50.append (r51)))
  simp only [observe,p48.pc,p49.pc,p50.pc,p51.pc,List.cons_append,List.nil_append] at run
  let t := ope824000000 u52
  have call := site52 e p52 (by rw [p52.pc,segment_target e]; exact segment_canonical e)
  have target : t.rip = a.b.segmentEntry := by
    unfold t ope824000000; dsimp only
    rw [p52.pc]; exact segment_target e
  have resume : u52.rip + 5 = a.b.segmentResume os.profile := by
    rw [p52.pc,BitVec.add_assoc]
    cases os <;> rfl
  have path := run.append call

  have args : frameBase (buffers a) = a.b.args os.profile := by
    cases os <;> exact (BitVec.add_zero _).symm
  have ctl : Control a m u52 := ⟨c.sp,c.frame,c.view,c.spill⟩
  obtain ⟨frame,view,spill,link,stored⟩ := nested_return e ctl (t := t) (a.b.segmentResume os.profile)
    (by rw [← resume]; rfl)
  refine ⟨t,?_,frame,view,spill,c.live,c.ambient,
    (congrArg (· - 8) c.sp).trans (child_stack a),target,?_,k.state,c.sp.trans args,k.payload,k.output,?_,?_⟩
  · have sp : u52.regs.rsp = frameBase (buffers a) := c.sp
    simp only [observe,List.cons_append,List.nil_append,p52.pc,sp] at path
    exact path
  · change t.mem.readSize .q (s.regs.rsp-8) = _
    rw [c.sp]; exact link
  · rw [stored,stackKeeps e.geometry (nested_cell e).1.read]; exact k.slot
  · rw [stored]
    exact Packed.keepBelow e.geometry k.args _ _ (by rw [(nested_cell e).2,args]; exact Nat.le_refl _)

end Quic.OnStreamFrame.X86_64
