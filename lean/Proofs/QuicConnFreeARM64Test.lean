import Proofs.QuicConnFreeARM64Clear
import Proofs.QuicRxLimitsARM64Flags
import Proofs.QuicConnFreeARM64Fetch
import Proofs.QuicConnFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.ARM64

open Arm64
open Quic.Baseline Quic.ConnFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes} {off i : Nat}
open Quic.StreamFree (shape)
open Quic.HeapAlloc (Heap)

open Quic.HeapAlloc (noBlock)

theorem stream_test (e : Loaded load a) (r : Ready a (.loop i) m s) :
    ∃ t, Runs a (streamTest (buffers a)) s t ∧ Control a m t ∧
      reg t 20 = BitVec.ofNat 64 i ∧
      (if i = noBlock then t.pc = (buffers a).entry + BitVec.ofNat 64 272 else t.pc = (buffers a).entry + BitVec.ofNat 64 224) := by
  have c := r.control
  have current : reg s 20 = BitVec.ofNat 64 i := r.locals.1
  have small : i < 2^64 := r.locals.2
  have iff_end : BitVec.ofNat 64 i = -1 ↔ i = noBlock := by
    constructor
    · intro eq
      have n := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at n
      exact n
    · rintro rfl; rfl
  have p0 := c.atPC (off := 216) r.pc
  let u1 := opb100069f s
  have r0 := site54 e p0
  have p1 : At a u1 220 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  have r1 := site55 e p1
  have test : ConditionHolds .EQ u1.pstate = decide (i = noBlock) := by
    refine (Quic.RxLimits.ARM64.cmn_eq (reg s 20)).trans ?_
    change decide (reg s 20 = -1) = _
    simp only [current,iff_end]
  have run := r0.append r1
  simp only [observe,List.cons_append,List.nil_append] at run
  refine ⟨_,run,?_⟩
  unfold op540001a0
  simp only [test,decide_eq_true_eq]
  split
  · refine ⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩,current,?_⟩
    change u1.pc + 52 = _
    rw [p1.pc,BitVec.add_assoc]; rfl
  · refine ⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩,current,?_⟩
    change u1.pc + 4 = _
    rw [p1.pc,BitVec.add_assoc]; rfl

theorem leave (e : Loaded load a) (r : Ready a (.loop noBlock) m s) :
    ∃ t, Runs a (streamTest (buffers a) ++ epilogue (buffers a) a.input.layout) s t ∧
      Done a (finish a.input.layout m) t := by
  obtain ⟨u,test,c,_,pc⟩ := stream_test e r
  rw [if_pos rfl] at pc
  obtain ⟨t,path,done⟩ := clear_exit e c pc
  exact ⟨t,test.append path,done⟩

end Quic.ConnFree.ARM64
