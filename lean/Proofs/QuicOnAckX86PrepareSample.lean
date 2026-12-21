import Proofs.QuicOnAckX86ChooseDelay
import Proofs.QuicOnAckSampleArgs

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}


structure SampleRegs (a : Invocation os) (s : Cpu) : Prop where
  conn : s.regs.rdi = a.b.connection
  latest : s.regs.rsi = (latestPtr os.profile a.b)
  delay : s.regs.rdx = (delayPtr os.profile a.b)
  now : s.regs.rcx = a.b.clock

def prepareSampleLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+621,5,[(.write,cell p b 56,8)]⟩,
   ⟨b.entry+626,3,[]⟩,
   ⟨b.entry+629,5,[]⟩,
   ⟨b.entry+634,5,[]⟩,
   ⟨b.entry+639,7,[]⟩]

theorem prepareSampleScope (e : Loaded l a) : Scoped os.profile a.b (prepareSampleLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 621)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 56,8)) (.inr (g.frameWord (off := 56) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 626)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 629)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 634)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 639)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem prepareSample (e : Loaded l a) (h : Sampled a q k m u z v s 621)
    (due : s.regs.rax = (ackDelay q)) :
    ∃ t, Path engine os.profile a.b (prepareSampleLog os.profile a.b) s t ∧
      Active a q t 646 ∧
      Installed os.profile a.b u (bytes t.mem)
        (sampleSlots os.profile v (ackDelay q) (localSlots a q k m z)) ∧
      SampleRegs a t := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+621 := act.pc
  have wr : writes os.profile a.b (cell os.profile a.b 56) 8 :=
    .inr (g.frameWord (by cases os <;> decide) (by decide))
  have r0 := at_inst621 (s := u0) e act.frame act.live p0
  let u1 := inst621 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.write,u0.regs.rsp+56,8)]⟩] u0 u1 at r0
  rw [p0,act.sp] at r0
  have p1 : u1.rip = a.b.entry+626 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨fr,mem0⟩ := store_at e act.frame (s := s) (t := u1) (w := ackDelay q) wr (by
    change s.mem.writeSize .q (s.regs.rsp+56) s.regs.rax = _
    rw [act.sp,due];rfl)
  have bank := h.bank.push g (i := 56) (w := ackDelay q)
    (by cases os <;> decide) (by decide) (by unfold localSlots;split <;> simp [stageSlots,saved]) mem0
  have r1 := at_inst626 (s := u1) e fr act.live p1
  let u2 := inst626 u1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+629 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst629 (s := u2) e fr act.live p2
  let u3 := inst629 u2
  change Path engine os.profile a.b [⟨u2.rip,5,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+634 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst634 (s := u3) e fr act.live p3
  let u4 := inst634 u3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+639 := by
    change u3.rip+5 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst639 (s := u4) e fr act.live p4
  let u5 := inst639 u4
  change Path engine os.profile a.b [⟨u4.rip,7,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have p5 : u5.rip = a.b.entry+646 := by
    change u4.rip+7 = _
    rw [p4,BitVec.add_assoc];rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),⟨fr,p5,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,?_,
    ⟨act.connection,?_,?_,?_⟩⟩
  · cases os <;> exact bank
  · change s.regs.rsp+48 = _
    rw [act.sp];cases os <;> rfl
  · change s.regs.rsp+56 = _
    rw [act.sp];cases os <;> rfl
  · change s.regs.r15+208 = _
    rw [act.arena];rfl

end Quic.OnAck.X86_64
