import Proofs.QuicConnFreeX86Clear
import Proofs.QuicRxLimitsX86_64Flags
import Proofs.QuicConnFreeX86Fetch
import Proofs.QuicConnFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.X86_64

open X86
open Quic.Baseline Quic.ConnFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes} {off i : Nat}
open Quic.StreamFree (shape)
open Quic.HeapAlloc (Heap)

open Quic.HeapAlloc (noBlock)

theorem stream_test (e : Loaded load a) (r : Ready a (.loop i) m s) :
    ∃ t, Runs a (streamTest (buffers a)) s t ∧ Control a m t ∧
      t.regs.r12 = BitVec.ofNat 64 i ∧
      (if i = noBlock then t.rip = (buffers a).entry + BitVec.ofNat 64 312 else t.rip = (buffers a).entry + BitVec.ofNat 64 257) := by
  have c := r.control
  have current : s.regs.r12 = BitVec.ofNat 64 i := r.locals.1
  have small : i < 2^64 := r.locals.2
  have iff_end : BitVec.ofNat 64 i = -1 ↔ i = noBlock := by
    constructor
    · intro eq
      have n := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at n
      exact n
    · rintro rfl; rfl
  have p0 := c.atPC (off := 251) r.pc
  let u1 : Cpu := {s with flags := Flags.sub .q s.regs.r12 (-1) s.flags, rip := s.rip+4}
  have r0 := site56 e p0
  have p1 : At a u1 255 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  have r1 := site57 e p1
  have test : Cc.e.eval u1.flags = decide (i = noBlock) := by
    refine (Quic.RxLimits.X86_64.cmp_e s.regs.r12 (-1) s.flags).trans ?_
    change decide (s.regs.r12 = -1) = _
    simp only [current,iff_end]
  have run := r0.append r1
  simp only [observe,List.cons_append,List.nil_append,p0.pc,p1.pc] at run
  refine ⟨_,run,?_⟩
  unfold op7437
  simp only [test,decide_eq_true_eq]
  split
  · have target : u1.rip + 2 + 55 = (buffers a).entry + BitVec.ofNat 64 312 := by
      rw [p1.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
    have valid := code_canonical e 312 (by decide)
    simp only [Cpu.setRipChecked,target,valid,if_true]
    exact ⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.conn⟩,current,trivial⟩
  · refine ⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.conn⟩,current,?_⟩
    change u1.rip + 2 = _
    rw [p1.pc,BitVec.add_assoc]; rfl

theorem leave (e : Loaded load a) (r : Ready a (.loop noBlock) m s) :
    ∃ t, Runs a (streamTest (buffers a) ++ epilogue (buffers a) a.input.layout) s t ∧
      Done a (finish a.input.layout m) t := by
  obtain ⟨u,test,c,_,pc⟩ := stream_test e r
  rw [if_pos rfl] at pc
  obtain ⟨t,path,done⟩ := clear_exit e c pc
  exact ⟨t,test.append path,done⟩

end Quic.ConnFree.X86_64
