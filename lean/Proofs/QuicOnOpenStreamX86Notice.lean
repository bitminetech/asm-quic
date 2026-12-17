import Proofs.QuicOnOpenStreamX86Success
import Proofs.QuicOnOpenStreamNotify

namespace Quic.OnOpenStream.X86_64

open X86
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

set_option maxHeartbeats 640000

def noticeLog (p : Buffers) : List Event :=
  [⟨p.entry + 108, 5, []⟩,
   ⟨p.entry + 113, 5, []⟩,
   ⟨p.entry + 118, 5, [(.write,localAt p 32,8)]⟩,
   ⟨p.entry + 123, 5, [(.write,localAt p 40,8)]⟩,
   ⟨p.entry + 128, 3, []⟩,
   ⟨p.entry + 131, 5, []⟩,
   ⟨p.entry + 136, 5, []⟩]

theorem notice_scope (e : Loaded load a) : Scoped os.profile a.b (noticeLog a.b) := by
  have size : (a.b.code os.profile).size = 188 := by cases os <;> rfl
  obtain ⟨cell1,pos1⟩ := temp_position e (d := 32) (by decide) (by decide)
  obtain ⟨cell2,pos2⟩ := temp_position e (d := 40) (by decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 108) (w := 5) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 113) (w := 5) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 118) (w := 5) (by rw [size];decide) (by decide) (singleAccess (.inr cell1.write))) ?_
  refine Scoped.cons (e.geometry.observed (d := 123) (w := 5) (by rw [size];decide) (by decide) (singleAccess (.inr cell2.write))) ?_
  refine Scoped.cons (e.geometry.observed (d := 128) (w := 3) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 131) (w := 5) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 136) (w := 5) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem stage_notice (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 108) :
    ∃ t, Runs a (noticeLog a.b) s t ∧ Control a (original a) t ∧ Notice os.profile a.b (bytes t.mem) ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 141 ∧ t.regs.rdi = a.b.actions ∧
      t.regs.rsi = a.b.appendArg os.profile ∧
      t.regs.rdx = a.b.output os.profile := by
  obtain ⟨cell1,pos1⟩ := temp_position e (d := 32) (by decide) (by decide)
  obtain ⟨cell2,pos2⟩ := temp_position e (d := 40) (by decide) (by decide)
  have p29 := c.atPC (off := 108) pc
  let u30 : Cpu := {s with regs := {s.regs with rdi := 6}, rip := s.rip+5}
  have r29 := site29 e p29
  have p30 : At a u30 113 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 5 = _
    rw [p29.pc,BitVec.add_assoc]
    rfl
  let u31 : Cpu := {u30 with regs := {u30.regs with rsi := 40}, rip := u30.rip+5}
  have r30 := site30 e p30
  have p31 : At a u31 118 := by
    refine ⟨?_,c.live,c.frame⟩
    change u30.rip + 5 = _
    rw [p30.pc,BitVec.add_assoc]
    rfl
  let u32 : Cpu := {u31 with mem := u31.mem.writeSize .q (u31.regs.rsp+32) u31.regs.rdi, rip := u31.rip+5}
  have r31 := site31 e p31
  have sp1 : u31.regs.rsp = frameBase a.b := c.sp
  obtain ⟨f1,m1⟩ := store_at e p31.frame (t := u32) (w := 6)
    (.inr cell1.write) (by rw [localAt,← sp1];rfl)
  obtain ⟨view1,spill1,event1⟩ := temp_store e c (t := u32) (d := 32)
    (w := 6) (by decide) (by decide) (by decide) m1
  have c1 : Control a (original a) u32 :=
    ⟨f1,view1,spill1,c.live,c.ambient,c.reserved,c.sp,c.state,c.actions,event1⟩
  have p32 : At a u32 123 := by
    refine ⟨?_,c.live,f1⟩
    change u31.rip + 5 = _
    rw [p31.pc,BitVec.add_assoc]
    rfl
  let u33 : Cpu := {u32 with mem := u32.mem.writeSize .q (u32.regs.rsp+40) u32.regs.rsi, rip := u32.rip+5}
  have r32 := site32 e p32
  have sp2 : u32.regs.rsp = frameBase a.b := c.sp
  obtain ⟨f2,m2⟩ := store_at e p32.frame (t := u33) (w := 40)
    (.inr cell2.write) (by rw [localAt,← sp2];rfl)
  obtain ⟨view2,spill2,event2⟩ := temp_store e c1 (t := u33) (d := 40)
    (w := 40) (by decide) (by decide) (by decide) m2
  have c2 : Control a (original a) u33 :=
    ⟨f2,view2,spill2,c.live,c.ambient,c.reserved,c.sp,c.state,c.actions,event2⟩
  have p33 : At a u33 128 := by
    refine ⟨?_,c.live,f2⟩
    change u32.rip + 5 = _
    rw [p32.pc,BitVec.add_assoc]
    rfl
  let u34 : Cpu := {u33 with regs := {u33.regs with rdi := u33.regs.rbp}, rip := u33.rip+3}
  have r33 := site33 e p33
  have p34 : At a u34 131 := by
    refine ⟨?_,c.live,f2⟩
    change u33.rip + 3 = _
    rw [p33.pc,BitVec.add_assoc]
    rfl
  let u35 : Cpu := {u34 with regs := {u34.regs with rsi := u34.regs.rsp + 32}, rip := u34.rip+5}
  have r34 := site34 e p34
  have p35 : At a u35 136 := by
    refine ⟨?_,c.live,f2⟩
    change u34.rip + 5 = _
    rw [p34.pc,BitVec.add_assoc]
    rfl
  let u36 : Cpu := {u35 with regs := {u35.regs with rdx := u35.regs.rsp + 48}, rip := u35.rip+5}
  have r35 := site35 e p35
  have p36 : At a u36 141 := by
    refine ⟨?_,c.live,f2⟩
    change u35.rip + 5 = _
    rw [p35.pc,BitVec.add_assoc]
    rfl
  refine ⟨u36,?_,⟨c2.frame,c2.view,c2.spill,c2.live,c2.ambient,c2.reserved,c2.sp,c2.state,c2.actions,c2.event⟩,?_,p36.pc,c.actions,?_,?_⟩
  · have run := ((((((r29.append r30).append r31).append r32).append r33).append r34).append r35)
    simp only [observe,List.cons_append,List.nil_append,p29.pc,p30.pc,p31.pc,p32.pc,p33.pc,p34.pc,p35.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes] at run
    simp [sp1,sp2] at run
    exact run
  · have writtenPair := m2.trans (congrArg (fun b => written b (localAt a.b 40) 40) m1)
    exact notice (u := localAt a.b 32) (v := localAt a.b 40) (b := a.b) (p := os.profile)
      (by cases os <;> rfl)
      (by unfold Buffers.appendArg;rw [BitVec.add_assoc];cases os <;> rfl)
      (by omega) writtenPair
  · have eq : a.b.appendArg os.profile = frameBase a.b + 32 := by
      cases os <;> rfl
    rw [eq]
    exact congrArg (· + 32) c.sp
  · have eq : a.b.output os.profile = frameBase a.b + 48 := by
      unfold Buffers.output Buffers.appendArg;rw [BitVec.add_assoc];cases os <;> rfl
    rw [eq]
    exact congrArg (· + 48) c.sp

end Quic.OnOpenStream.X86_64
