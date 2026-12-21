import Proofs.QuicOnAckARM64Enter
import Proofs.QuicOnAckARM64SpaceBack
import Proofs.QuicOnAckFields

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {q : Request} {k : SpaceID}

def frozen (a : Invocation os) (q : Request) (m : Bytes) : List (Nat × Address) :=
  (32,snapshot a.b m)::saved a.initial

def pickLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+60,4,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+64,4,[]⟩,
   ⟨b.entry+68,4,[(.write,cell p b 32,8)]⟩,
   ⟨b.entry+72,4,[]⟩,
   ⟨b.entry+76,4,[(.write,cell p b 160,8)]⟩,
   ⟨b.entry+80,4,[]⟩,
   ⟨b.entry+84,4,[]⟩]

theorem pickScope (e : Loaded l a) : Scoped os.profile a.b (pickLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 60)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (.inl (g.connHit (d := 72) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 64)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 68)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 32,8)) (.inr (g.frameWord (off := 32) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 72)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 76)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 160,8)) (.inr (g.frameWord (off := 160) (by cases os <;> decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 80)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 84)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem pick (e : Loaded l a) (act : Active a q s 60)
    (bank : Installed os.profile a.b m (bytes s.mem) (saved a.initial))
    (batch : reg s 25 = 0) (key : q.space = k.value) :
    ∃ t, Path engine os.profile a.b (pickLog os.profile a.b) s t ∧
      Active a q t 88 ∧ Installed os.profile a.b m (bytes t.mem)
        ((160,k.value)::frozen a q m) ∧
      reg t 25 = 0 ∧ reg t 0 = (spaceIn os.profile a.b) ∧
      reg t 1 = (spaceOut os.profile a.b) := by
  have g := e.geometry
  have hit := g.connHit (d := 72) (n := 8) (by decide) (by decide)
  have fit := subvalid g.state hit
  have val0 : s.mem.read64 (reg s 19+72) = wordAt m (a.b.connection+72) := by
    erw [act.connection,read_word _ _ fit]
    exact bank.field g (d := 72) (by decide)
  let u0 := s
  have p0 : u0.pc = a.b.entry+60 := act.pc
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [act.sp];exact g.fp_aligned
  have r0 := at_inst60 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [act.connection]; exact .inl hit))
  let u1 := inst60 u0
  change Path engine os.profile a.b [⟨a.b.entry+60,4,[(.read,reg u0 19+72,8)]⟩] u0 u1 at r0
  rw [act.connection] at r0
  have p1 : u1.pc = a.b.entry+64 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst64 (s := u1) e act.frame act.live p1
  let u2 := inst64 u1
  change Path engine os.profile a.b [⟨a.b.entry+64,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+68 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have sp2 : u2.sp = a.b.fp os.profile := act.sp
  have wr2 : writes os.profile a.b (cell os.profile a.b 32) 8 := .inr (g.frameWord (off := 32) (by cases os <;> decide) (by decide))
  have val2 : reg u2 9 = snapshot a.b m := by
    change s.mem.read64 (reg s 19+72) &&& 262144 = _
    rw [val0];rfl
  have r2 := at_inst68 (s := u2) e act.frame act.live p2 al (act.frame.write e _ _ (by rw [sp2];exact wr2))
  let u3 := inst68 u2
  change Path engine os.profile a.b [⟨a.b.entry+68,4,[(.write,u2.sp+32,8)]⟩] u2 u3 at r2
  rw [sp2] at r2
  have p3 : u3.pc = a.b.entry+72 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  obtain ⟨f3,mem3⟩ := store_at e act.frame (s := u2) (t := u3) (w := snapshot a.b m) wr2 (by
    change u2.mem.write64 (u2.sp+32) (reg u2 9) = _
    rw [sp2,val2];rfl)
  have b3 := bank.push (i := 32) (w := snapshot a.b m) g
    (by cases os <;> decide) (by decide) (by simp [saved]) mem3
  have r3 := at_inst72 (s := u3) e f3 act.live p3
  let u4 := inst72 u3
  change Path engine os.profile a.b [⟨a.b.entry+72,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+76 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have sp4 : u4.sp = a.b.fp os.profile := act.sp
  have wr4 : writes os.profile a.b (cell os.profile a.b 160) 8 := .inr (g.frameWord (off := 160) (by cases os <;> decide) (by decide))
  have val4 : reg u4 1 = k.value := by
    exact act.space.trans key
  have r4 := at_inst76 (s := u4) e f3 act.live p4 al (f3.write e _ _ (by rw [sp4];exact wr4))
  let u5 := inst76 u4
  change Path engine os.profile a.b [⟨a.b.entry+76,4,[(.write,u4.sp+160,8)]⟩] u4 u5 at r4
  rw [sp4] at r4
  have p5 : u5.pc = a.b.entry+80 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  obtain ⟨f5,mem5⟩ := store_at e f3 (s := u4) (t := u5) (w := k.value) wr4 (by
    change u4.mem.write64 (u4.sp+160) (reg u4 1) = _
    rw [sp4,val4];rfl)
  have b5 := b3.push (i := 160) (w := k.value) g
    (by cases os <;> decide) (by decide) (by simp [saved]) mem5
  have r5 := at_inst80 (s := u5) e f5 act.live p5
  let u6 := inst80 u5
  change Path engine os.profile a.b [⟨a.b.entry+80,4,[]⟩] u5 u6 at r5
  have p6 : u6.pc = a.b.entry+84 := by
    change u5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  have r6 := at_inst84 (s := u6) e f5 act.live p6
  let u7 := inst84 u6
  change Path engine os.profile a.b [⟨a.b.entry+84,4,[]⟩] u6 u7 at r6
  have p7 : u7.pc = a.b.entry+88 := by
    change u6.pc+4 = _
    rw [p6,BitVec.add_assoc];rfl
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),⟨f5,p7,act.sp,act.arena,act.ranges,act.space,act.count,
    act.delay,act.connection,act.live,act.vectors,act.platform⟩,b5,batch,?_,?_⟩
  · change s.sp+160 = _
    rw [act.sp];cases os <;> rfl
  · change s.sp+168 = _
    rw [act.sp];cases os <;> rfl

end Quic.OnAck.ARM64
