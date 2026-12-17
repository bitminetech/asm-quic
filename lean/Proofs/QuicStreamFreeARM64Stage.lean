import Proofs.QuicStreamFreeARM64Begin
import Proofs.QuicRxLimitsARM64Flags
import Proofs.QuicStreamFreeARM64Fetch
import Proofs.QuicStreamFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.ARM64

open Arm64
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes} {i j : Nat} {v : Address}

def Wanted (a : Invocation os) (s : State) := reg s 22 = (BitVec.ofNat 64 a.input.layout.index)

def Candidate (s : State) (i : Nat) := reg s 9 = (BitVec.ofNat 64 i)

structure Staged (a : Invocation os) (m : Bytes) (s : State) (d : Nat) (v : Address) : Prop where
  control : Control a m s
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 d
  arg : wordAt (bytes s.mem) (inputCell (buffers a)) = v

theorem Control.stage_mem (e : Loaded load a) (c : Control a m s)
    (mem : bytes t.mem = written (bytes s.mem) (inputCell (buffers a)) v) :
    View (buffers a) (bytes t.mem) m ∧
      Spill (saveBase (buffers a)) (saved a) (bytes t.mem) ∧
      wordAt (bytes t.mem) (inputCell (buffers a)) = v := by
  rw [mem]
  exact ⟨c.view.stack e.geometry (inputCell_fit e).read _,inputCell_store e c.spill _,wordWritten _ _ _⟩

theorem valid_seek (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 200) (valid : i < a.input.layout.streams)
    (x : Candidate s i) (wanted : Wanted a s) :
    ∃ t, Runs a ((seekLog (buffers a)).take 2) s t ∧ Control a m t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 208 ∧ Candidate t i ∧ Wanted a t := by
  have diff := ((a.input.arena e.geometry).index_word valid).2
  have p50 : At a s 200 := c.atPC pc
  let u51 := opb100053f s
  have r50 := site50 e p50
  have p51 : At a u51 204 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p50.pc,BitVec.add_assoc]
    rfl
  let u52 := op540001c0 u51
  have r51 := site51 e p51
  have skip : ConditionHolds .EQ u51.pstate = false := by
    have no : reg s 9 ≠ -1 := by
      unfold Candidate at x
      rw [x]
      exact diff
    exact (Quic.RxLimits.ARM64.cmn_eq (reg s 9)).trans (decide_eq_false no)
  refine ⟨u52,?_,?_⟩
  · have run := r50.append r51
    simp only [observe,List.cons_append,List.nil_append] at run
    exact run
  · unfold u52 op540001c0
    rw [if_neg (by rw [skip]; decide)]
    refine ⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.stream,c.conn⟩,?_,x,wanted⟩
    change u51.pc + 4 = _
    rw [p51.pc,BitVec.add_assoc]
    rfl

end Quic.StreamFree.ARM64
