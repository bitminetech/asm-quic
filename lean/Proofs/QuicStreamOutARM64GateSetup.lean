import Proofs.QuicStreamOutGateContext
import Proofs.QuicStreamOutARM64GateSites
import Proofs.QuicStreamOutARM64Invoke

namespace Quic.StreamOut.ARM64
variable {ctx : Registered.GateContext}
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}

variable {n : Nat} {m : Bytes}

structure BeforeGate (a : Invocation os) (t : Arm64.State) (c : Control) (n : Nat) (m : Bytes) : Prop where
  active : Active a t (callOffset (gateCall c)) n
  bank : Installed os.profile a.b m (bytes t.mem) ((48,1)::controlSlots a)
  arg0 : reg t 0 = a.b.connection
  arg1 : reg t 1 = a.b.packet + 40
  arg2 : reg t 2 = gateSpace os.profile a.b
  arg3 : reg t 3 = localPtr os.profile a.b 48
  arg4 : reg t 4 = localPtr os.profile a.b 56

def setupResetLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+136,4,[]⟩,
   ⟨b.entry+140,4,[(.write,cell p b 48,8)]⟩,
   ⟨b.entry+144,4,[]⟩,
   ⟨b.entry+148,4,[]⟩,
   ⟨b.entry+152,4,[]⟩,
   ⟨b.entry+156,4,[]⟩,
   ⟨b.entry+160,4,[]⟩]

theorem setupReset (e : Loaded l a) (h : Active a s 136 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) :
    ∃ t, Path engine os.profile a.b (setupResetLog os.profile a.b) s t ∧
      BeforeGate a t .reset n m ∧ Scoped os.profile a.b (setupResetLog os.profile a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 48) (by cases os <;> decide)
  have p0 : s.pc = a.b.entry + 136 := h.pc
  have f0 := h.frame
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst136 s
  have r0 := at_inst136 (s := s) e f0 h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+136,4,[]⟩] s u1 at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 140 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst140 u1
  have loc : u1.sp+48 = cell os.profile a.b 48 := by
    change s.sp+48 = _
    rw [h.sp]; rfl
  have r1 := at_inst140 (s := u1) e f1 h.live p1 al (f1.write e _ _ (by rw [loc];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+140,4,[(.write,u1.sp+48,8)]⟩] u1 u2 at r1
  rw [loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := 1) wr (by rw [← loc];rfl)
  have pushed := bank.push (i := 48) (w := 1) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,saved]) mem
  have p2 : u2.pc = a.b.entry + 144 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst144 u2
  have r2 := at_inst144 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+144,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 148 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst148 u3
  have r3 := at_inst148 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+148,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 152 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst152 u4
  have r4 := at_inst152 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+152,4,[]⟩] u4 u5 at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry + 156 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst156 u5
  have r5 := at_inst156 (s := u5) e f5 h.live p5
  change Path engine os.profile a.b [⟨a.b.entry+156,4,[]⟩] u5 u6 at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.pc = a.b.entry + 160 := by
    change u5.pc + 4 = _
    rw [p5,BitVec.add_assoc]; rfl
  let u7 := inst160 u6
  have r6 := at_inst160 (s := u6) e f6 h.live p6
  change Path engine os.profile a.b [⟨a.b.entry+160,4,[]⟩] u6 u7 at r6
  have f7 : Framed a u7 := f6
  have p7 : u7.pc = a.b.entry + 164 := by
    change u6.pc + 4 = _
    rw [p6,BitVec.add_assoc]; rfl
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),⟨⟨f7,p7,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,pushed,
    h.connection,congrArg (· + 40) h.packet,?_,?_,?_⟩,?_⟩
  · change reg s 26 = _
    rw [h.space];cases os <;> rfl
  · change s.sp + 48 = _
    rw [h.sp];cases os <;> rfl
  · change s.sp + 56 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 136)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 140)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 48,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 144)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 148)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 152)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 156)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 160)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def setupStopLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+400,4,[]⟩,
   ⟨b.entry+404,4,[(.write,cell p b 48,8)]⟩,
   ⟨b.entry+408,4,[]⟩,
   ⟨b.entry+412,4,[]⟩,
   ⟨b.entry+416,4,[]⟩,
   ⟨b.entry+420,4,[]⟩,
   ⟨b.entry+424,4,[]⟩]

theorem setupStop (e : Loaded l a) (h : Active a s 400 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) :
    ∃ t, Path engine os.profile a.b (setupStopLog os.profile a.b) s t ∧
      BeforeGate a t .stop n m ∧ Scoped os.profile a.b (setupStopLog os.profile a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 48) (by cases os <;> decide)
  have p0 : s.pc = a.b.entry + 400 := h.pc
  have f0 := h.frame
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst400 s
  have r0 := at_inst400 (s := s) e f0 h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+400,4,[]⟩] s u1 at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 404 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst404 u1
  have loc : u1.sp+48 = cell os.profile a.b 48 := by
    change s.sp+48 = _
    rw [h.sp]; rfl
  have r1 := at_inst404 (s := u1) e f1 h.live p1 al (f1.write e _ _ (by rw [loc];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+404,4,[(.write,u1.sp+48,8)]⟩] u1 u2 at r1
  rw [loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := 1) wr (by rw [← loc];rfl)
  have pushed := bank.push (i := 48) (w := 1) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,saved]) mem
  have p2 : u2.pc = a.b.entry + 408 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst408 u2
  have r2 := at_inst408 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+408,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 412 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst412 u3
  have r3 := at_inst412 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+412,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 416 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst416 u4
  have r4 := at_inst416 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+416,4,[]⟩] u4 u5 at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry + 420 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst420 u5
  have r5 := at_inst420 (s := u5) e f5 h.live p5
  change Path engine os.profile a.b [⟨a.b.entry+420,4,[]⟩] u5 u6 at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.pc = a.b.entry + 424 := by
    change u5.pc + 4 = _
    rw [p5,BitVec.add_assoc]; rfl
  let u7 := inst424 u6
  have r6 := at_inst424 (s := u6) e f6 h.live p6
  change Path engine os.profile a.b [⟨a.b.entry+424,4,[]⟩] u6 u7 at r6
  have f7 : Framed a u7 := f6
  have p7 : u7.pc = a.b.entry + 428 := by
    change u6.pc + 4 = _
    rw [p6,BitVec.add_assoc]; rfl
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),⟨⟨f7,p7,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,pushed,
    h.connection,congrArg (· + 40) h.packet,?_,?_,?_⟩,?_⟩
  · change reg s 26 = _
    rw [h.space];cases os <;> rfl
  · change s.sp + 48 = _
    rw [h.sp];cases os <;> rfl
  · change s.sp + 56 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 400)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 404)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 48,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 408)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 412)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 416)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 420)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 424)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def setupCreditLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+624,4,[]⟩,
   ⟨b.entry+628,4,[(.write,cell p b 48,8)]⟩,
   ⟨b.entry+632,4,[]⟩,
   ⟨b.entry+636,4,[]⟩,
   ⟨b.entry+640,4,[]⟩,
   ⟨b.entry+644,4,[]⟩,
   ⟨b.entry+648,4,[]⟩]

theorem setupCredit (e : Loaded l a) (h : Active a s 624 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) :
    ∃ t, Path engine os.profile a.b (setupCreditLog os.profile a.b) s t ∧
      BeforeGate a t .credit n m ∧ Scoped os.profile a.b (setupCreditLog os.profile a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 48) (by cases os <;> decide)
  have p0 : s.pc = a.b.entry + 624 := h.pc
  have f0 := h.frame
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst624 s
  have r0 := at_inst624 (s := s) e f0 h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+624,4,[]⟩] s u1 at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 628 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst628 u1
  have loc : u1.sp+48 = cell os.profile a.b 48 := by
    change s.sp+48 = _
    rw [h.sp]; rfl
  have r1 := at_inst628 (s := u1) e f1 h.live p1 al (f1.write e _ _ (by rw [loc];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+628,4,[(.write,u1.sp+48,8)]⟩] u1 u2 at r1
  rw [loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := 1) wr (by rw [← loc];rfl)
  have pushed := bank.push (i := 48) (w := 1) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,saved]) mem
  have p2 : u2.pc = a.b.entry + 632 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst632 u2
  have r2 := at_inst632 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+632,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 636 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst636 u3
  have r3 := at_inst636 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+636,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 640 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst640 u4
  have r4 := at_inst640 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+640,4,[]⟩] u4 u5 at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry + 644 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst644 u5
  have r5 := at_inst644 (s := u5) e f5 h.live p5
  change Path engine os.profile a.b [⟨a.b.entry+644,4,[]⟩] u5 u6 at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.pc = a.b.entry + 648 := by
    change u5.pc + 4 = _
    rw [p5,BitVec.add_assoc]; rfl
  let u7 := inst648 u6
  have r6 := at_inst648 (s := u6) e f6 h.live p6
  change Path engine os.profile a.b [⟨a.b.entry+648,4,[]⟩] u6 u7 at r6
  have f7 : Framed a u7 := f6
  have p7 : u7.pc = a.b.entry + 652 := by
    change u6.pc + 4 = _
    rw [p6,BitVec.add_assoc]; rfl
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),⟨⟨f7,p7,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,pushed,
    h.connection,congrArg (· + 40) h.packet,?_,?_,?_⟩,?_⟩
  · change reg s 26 = _
    rw [h.space];cases os <;> rfl
  · change s.sp + 48 = _
    rw [h.sp];cases os <;> rfl
  · change s.sp + 56 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 624)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 628)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 48,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 632)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 636)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 640)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 644)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 648)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def gateSetupLog (p : Profile) (b : Buffers) : Control → List Event
  | .reset => setupResetLog p b
  | .stop => setupStopLog p b
  | .credit => setupCreditLog p b

theorem gateSetup (e : Loaded l a) (c : Control)
    (h : Active a s (guardExit c .gate) n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) :
    ∃ t, Path engine os.profile a.b (gateSetupLog os.profile a.b c) s t ∧
      BeforeGate a t c n m ∧ Scoped os.profile a.b (gateSetupLog os.profile a.b c) := by
  cases c
  · exact setupReset e h bank
  · exact setupStop e h bank
  · exact setupCredit e h bank

end Quic.StreamOut.ARM64
