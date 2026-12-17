import Proofs.QuicStreamFreeX86Begin
import Proofs.QuicRxLimitsX86_64Flags
import Proofs.QuicStreamFreeX86Fetch
import Proofs.QuicStreamFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.X86_64

open X86
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes} {i j : Nat} {v : Address}

def Wanted (a : Invocation os) (s : Cpu) := s.regs.r13 = (BitVec.ofNat 64 a.input.layout.index)

def Candidate (s : Cpu) (i : Nat) := s.regs.rax = (BitVec.ofNat 64 i)

structure Staged (a : Invocation os) (m : Bytes) (s : Cpu) (d : Nat) (v : Address) : Prop where
  control : Control a m s
  pc : s.rip = (buffers a).entry + BitVec.ofNat 64 d
  arg : wordAt (bytes s.mem) (inputCell (buffers a)) = v

theorem Control.stage_mem (e : Loaded load a) (c : Control a m s)
    (mem : bytes t.mem = written (bytes s.mem) (inputCell (buffers a)) v) :
    View (buffers a) (bytes t.mem) m ∧
      Spill (saveBase (buffers a)) (saved a) (bytes t.mem) ∧
      wordAt (bytes t.mem) (inputCell (buffers a)) = v := by
  rw [mem]
  exact ⟨c.view.stack e.geometry (inputCell_fit e).read _,inputCell_store e c.spill _,wordWritten _ _ _⟩

theorem valid_seek (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 205) (valid : i < a.input.layout.streams)
    (x : Candidate s i) (wanted : Wanted a s) :
    ∃ t, Runs a ((seekLog (buffers a)).take 2) s t ∧ Control a m t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 211 ∧ Candidate t i ∧ Wanted a t := by
  have diff := ((a.input.arena e.geometry).index_word valid).2
  have p52 : At a s 205 := c.atPC pc
  let u53 := op4883f8ff s
  have r52 := site52 e p52
  have p53 : At a u53 209 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 4 = _
    rw [p52.pc,BitVec.add_assoc]
    rfl
  let u54 := op743d u53
  have r53 := site53 e p53
  have skip : Cc.e.eval u53.flags = false := by
    have no : s.regs.rax ≠ -1 := by
      unfold Candidate at x
      rw [x]
      exact diff
    exact (Quic.RxLimits.X86_64.cmp_e s.regs.rax (-1) s.flags).trans (decide_eq_false no)
  refine ⟨u54,?_,?_⟩
  · have run := r52.append r53
    simp [observe,p52.pc,p53.pc] at run
    exact run
  · unfold u54 op743d
    rw [if_neg (by rw [skip]; decide)]
    refine ⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.stream,c.conn⟩,?_,x,wanted⟩
    change u53.rip + 2 = _
    rw [p53.pc,BitVec.add_assoc]
    rfl

end Quic.StreamFree.X86_64
