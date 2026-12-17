import Proofs.QuicOnOpenStreamARM64Success
import Proofs.QuicOnOpenStreamNotify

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

set_option maxHeartbeats 640000

def noticeLog (p : Buffers) : List Event :=
  [⟨p.entry + 120, 4, []⟩,
   ⟨p.entry + 124, 4, []⟩,
   ⟨p.entry + 128, 4, []⟩,
   ⟨p.entry + 132, 4, [(.write,localAt p 112,16)]⟩,
   ⟨p.entry + 136, 4, []⟩,
   ⟨p.entry + 140, 4, []⟩]

theorem notice_scope (e : Loaded load a) : Scoped os.profile a.b (noticeLog a.b) := by
  have size : (a.b.code os.profile).size = 196 := by cases os <;> rfl
  obtain ⟨cell1,pos1⟩ := temp_position e (d := 112) (by decide) (by decide)
  obtain ⟨cell2,pos2⟩ := temp_position e (d := 120) (by decide) (by decide)
  have ok : inside (a.b.scratch os.profile) (localAt a.b 112) 16 := by
    cases os <;> exact e.geometry.arg.1
  refine Scoped.cons (e.geometry.observed (d := 120) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 124) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 128) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 132) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr ok))) ?_
  refine Scoped.cons (e.geometry.observed (d := 136) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 140) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem stage_notice (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 120) :
    ∃ t, Runs a (noticeLog a.b) s t ∧ Control a (original a) t ∧ Notice os.profile a.b (bytes t.mem) ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 144 ∧ reg t 0 = a.b.actions ∧
      reg t 1 = a.b.appendArg os.profile ∧
      reg t 2 = a.b.output os.profile := by
  obtain ⟨cell1,pos1⟩ := temp_position e (d := 112) (by decide) (by decide)
  obtain ⟨cell2,pos2⟩ := temp_position e (d := 120) (by decide) (by decide)
  have p30 := c.atPC (off := 120) pc
  let u31 := opd28000c0 s
  have r30 := site30 e p30
  have p31 : At a u31 124 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p30.pc,BitVec.add_assoc]
    rfl
  let u32 := op9101c3e1 u31
  have r31 := site31 e p31
  have p32 : At a u32 128 := by
    refine ⟨?_,c.live,c.frame⟩
    change u31.pc + 4 = _
    rw [p31.pc,BitVec.add_assoc]
    rfl
  let u33 := opd2800509 u32
  have r32 := site32 e p32
  have p33 : At a u33 132 := by
    refine ⟨?_,c.live,c.frame⟩
    change u32.pc + 4 = _
    rw [p32.pc,BitVec.add_assoc]
    rfl
  have arg : reg u33 1 = localAt a.b 112 := congrArg (· + 112) c.sp
  have next : reg u33 1+8 = localAt a.b 120 := by rw [arg,localAt,BitVec.add_assoc];rfl
  have r33 := site33 e p33
    (by rw [arg]; exact p33.frame.write e _ _ (.inr (.inr cell1.write)))
    (by rw [next];exact p33.frame.write e _ _ (.inr (.inr cell2.write)))
  let mid := {u33 with mem := u33.mem.write64 (reg u33 1) (reg u33 0)}
  let u34 := opa9002420 u33
  obtain ⟨f1,m1⟩ := store_at e p33.frame (t := mid) (w := 6)
    (.inr cell1.write) (by rw [← arg];rfl)
  obtain ⟨view1,spill1⟩ := temp_store e c (t := mid) (d := 112)
    (w := 6) (by decide) (by decide) (by decide) m1
  have c1 : Control a (original a) mid :=
    ⟨f1,view1,spill1,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.actions,c.event⟩
  obtain ⟨f2,m2⟩ := store_at e f1 (t := u34) (w := 40)
    (.inr cell2.write) (by rw [← next];rfl)
  obtain ⟨view2,spill2⟩ := temp_store e c1 (t := u34) (d := 120)
    (w := 40) (by decide) (by decide) (by decide) m2
  have p34 : At a u34 136 := by
    refine ⟨?_,c.live,f2⟩
    change u33.pc + 4 = _
    rw [p33.pc,BitVec.add_assoc]
    rfl
  let u35 := opaa1503e0 u34
  have r34 := site34 e p34
  have p35 : At a u35 140 := by
    refine ⟨?_,c.live,f2⟩
    change u34.pc + 4 = _
    rw [p34.pc,BitVec.add_assoc]
    rfl
  let u36 := op910203e2 u35
  have r35 := site35 e p35
  have p36 : At a u36 144 := by
    refine ⟨?_,c.live,f2⟩
    change u35.pc + 4 = _
    rw [p35.pc,BitVec.add_assoc]
    rfl
  refine ⟨u36,?_,⟨f2,view2,spill2,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.actions,c.event⟩,?_,p36.pc,c.actions,?_,?_⟩
  · have run := (((((r30.append r31).append r32).append r33).append r34).append r35)
    simp only [observe,List.cons_append,List.nil_append,arg] at run

    exact run
  · have writtenPair := m2.trans (congrArg (fun b => written b (localAt a.b 120) 40) m1)
    exact notice (u := localAt a.b 112) (v := localAt a.b 120) (b := a.b) (p := os.profile)
      (by cases os <;> rfl)
      (by unfold Buffers.appendArg;rw [BitVec.add_assoc];cases os <;> rfl)
      (by omega) writtenPair
  · have eq : a.b.appendArg os.profile = frameBase a.b + 112 := by
      cases os <;> rfl
    rw [eq]
    exact congrArg (· + 112) c.sp
  · have eq : a.b.output os.profile = frameBase a.b + 128 := by
      unfold Buffers.output Buffers.appendArg;rw [BitVec.add_assoc];cases os <;> rfl
    rw [eq]
    exact congrArg (· + 128) c.sp

end Quic.OnOpenStream.ARM64
