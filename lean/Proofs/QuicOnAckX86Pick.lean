import Proofs.QuicOnAckX86Enter
import Proofs.QuicOnAckX86SpaceBack
import Proofs.QuicOnAckFields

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
variable {m : Bytes} {q : Request} {k : SpaceID}

def frozen (a : Invocation os) (q : Request) (m : Bytes) : List (Nat × Address) :=
  (64,snapshot a.b m)::(16,0)::(0,q.delay)::saved a.initial

def pickLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+60,4,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+64,5,[]⟩,
   ⟨b.entry+69,5,[(.write,cell p b 64,8)]⟩,
   ⟨b.entry+74,3,[]⟩,
   ⟨b.entry+77,5,[(.write,cell p b 96,8)]⟩,
   ⟨b.entry+82,5,[]⟩,
   ⟨b.entry+87,5,[]⟩]

theorem pickScope (e : Loaded l a) : Scoped os.profile a.b (pickLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 60)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (.inl (g.connHit (d := 72) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 64)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 69)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 64,8)) (.inr (g.frameWord (off := 64) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 74)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 77)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 96,8)) (.inr (g.frameWord (off := 96) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 82)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 87)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


private theorem narrow (w : Address) : Value.trunc .d (Value.trunc .d w &&& 262144) = w &&& 262144 := by
  simp only [Value.trunc,Size.mask]
  rw [BitVec.and_assoc, BitVec.and_assoc]
  rfl

theorem pick (e : Loaded l a) (act : Active a q s 60)
    (bank : Installed os.profile a.b m (bytes s.mem) ((16,0)::(0,q.delay)::saved a.initial))
    (key : q.space = k.value) :
    ∃ t, Path engine os.profile a.b (pickLog os.profile a.b) s t ∧
      Active a q t 92 ∧ Installed os.profile a.b m (bytes t.mem)
        ((96,k.value)::frozen a q m) ∧
      t.regs.rdi = (spaceIn os.profile a.b) ∧
      t.regs.rsi = (spaceOut os.profile a.b) := by
  have g := e.geometry
  have hit := g.connHit (d := 72) (n := 8) (by decide) (by decide)
  have fit := subvalid g.state hit
  have val0 : s.mem.readSize .q (s.regs.rbx+72) = wordAt m (a.b.connection+72) := by
    erw [act.connection,read_word _ _ fit]
    exact bank.field g (d := 72) (by decide)
  let u0 := s
  have p0 : u0.rip = a.b.entry+60 := act.pc
  have r0 := at_inst60 (s := u0) e act.frame act.live p0
  let u1 := inst60 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,u0.regs.rbx+72,8)]⟩] u0 u1 at r0
  rw [p0,act.connection] at r0
  have p1 : u1.rip = a.b.entry+64 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst64 (s := u1) e act.frame act.live p1
  let u2 := inst64 u1
  change Path engine os.profile a.b [⟨u1.rip,5,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+69 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  have sp2 : u2.regs.rsp = a.b.fp os.profile := act.sp
  have wr2 : writes os.profile a.b (cell os.profile a.b 64) 8 := .inr (g.frameWord (off := 64) (by cases os <;> decide) (by decide))
  have val2 : u2.regs.rax = snapshot a.b m := by
    change Value.trunc .d (Value.trunc .d (s.mem.readSize .q (s.regs.rbx+72)) &&& 262144) = _
    rw [val0]
    exact narrow _
  have r2 := at_inst69 (s := u2) e act.frame act.live p2
  let u3 := inst69 u2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,5,[(.write,u2.regs.rsp+64,8)]⟩] u2 u3 at r2
  rw [p2,sp2] at r2
  have p3 : u3.rip = a.b.entry+74 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  obtain ⟨f3,mem3⟩ := store_at e act.frame (s := u2) (t := u3) (w := snapshot a.b m) wr2 (by
    change u2.mem.writeSize .q (u2.regs.rsp+64) (u2.regs.rax) = _
    rw [sp2,val2];rfl)
  have b3 := bank.push (i := 64) (w := snapshot a.b m) g
    (by cases os <;> decide) (by decide) (by simp [saved]) mem3
  have r3 := at_inst74 (s := u3) e f3 act.live p3
  let u4 := inst74 u3
  change Path engine os.profile a.b [⟨u3.rip,3,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+77 := by
    change u3.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  have sp4 : u4.regs.rsp = a.b.fp os.profile := act.sp
  have wr4 : writes os.profile a.b (cell os.profile a.b 96) 8 := .inr (g.frameWord (off := 96) (by cases os <;> decide) (by decide))
  have val4 : u4.regs.rsi = k.value := by
    exact act.space.trans key
  have r4 := at_inst77 (s := u4) e f3 act.live p4
  let u5 := inst77 u4
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r4
  change Path engine os.profile a.b [⟨u4.rip,5,[(.write,u4.regs.rsp+96,8)]⟩] u4 u5 at r4
  rw [p4,sp4] at r4
  have p5 : u5.rip = a.b.entry+82 := by
    change u4.rip+5 = _
    rw [p4,BitVec.add_assoc];rfl
  obtain ⟨f5,mem5⟩ := store_at e f3 (s := u4) (t := u5) (w := k.value) wr4 (by
    change u4.mem.writeSize .q (u4.regs.rsp+96) (u4.regs.rsi) = _
    rw [sp4,val4];rfl)
  have b5 := b3.push (i := 96) (w := k.value) g
    (by cases os <;> decide) (by decide) (by simp [saved]) mem5
  have r5 := at_inst82 (s := u5) e f5 act.live p5
  let u6 := inst82 u5
  change Path engine os.profile a.b [⟨u5.rip,5,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have p6 : u6.rip = a.b.entry+87 := by
    change u5.rip+5 = _
    rw [p5,BitVec.add_assoc];rfl
  have r6 := at_inst87 (s := u6) e f5 act.live p6
  let u7 := inst87 u6
  change Path engine os.profile a.b [⟨u6.rip,5,[]⟩] u6 u7 at r6
  rw [p6] at r6
  have p7 : u7.rip = a.b.entry+92 := by
    change u6.rip+5 = _
    rw [p6,BitVec.add_assoc];rfl
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),⟨f5,p7,act.sp,act.arena,act.ranges,act.space,act.count,
    act.connection,act.live,act.direction,act.ambient⟩,b5,?_,?_⟩
  · change s.regs.rsp+96 = _
    rw [act.sp];cases os <;> rfl
  · change s.regs.rsp+104 = _
    rw [act.sp];cases os <;> rfl

end Quic.OnAck.X86_64
