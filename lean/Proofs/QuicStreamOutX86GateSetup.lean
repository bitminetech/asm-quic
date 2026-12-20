import Proofs.QuicStreamOutGateContext
import Proofs.QuicStreamOutX86GateSites
import Proofs.QuicStreamOutX86Invoke

namespace Quic.StreamOut.X86_64
variable {ctx : Registered.GateContext}
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}

variable {n : Nat} {m : Bytes}

structure BeforeGate (a : Invocation os) (t : Cpu) (c : Control) (n : Nat) (m : Bytes) : Prop where
  active : Active a t (callOffset (gateCall c)) n
  bank : Installed os.profile a.b m (bytes t.mem) ((48,1)::controlSlots a)
  arg0 : t.regs.rdi = a.b.connection
  arg1 : t.regs.rsi = a.b.packet + 40
  arg2 : t.regs.rdx = gateSpace os.profile a.b
  arg3 : t.regs.rcx = localPtr os.profile a.b 48
  arg4 : t.regs.r8 = localPtr os.profile a.b 56

def setupResetLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+148,9,[(.write,cell p b 48,8)]⟩,
   ⟨b.entry+157,3,[]⟩,
   ⟨b.entry+160,4,[]⟩,
   ⟨b.entry+164,5,[]⟩,
   ⟨b.entry+169,5,[]⟩,
   ⟨b.entry+174,5,[]⟩]

theorem setupReset (e : Loaded l a) (h : Active a s 148 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) :
    ∃ t, Path engine os.profile a.b (setupResetLog os.profile a.b) s t ∧
      BeforeGate a t .reset n m ∧ Scoped os.profile a.b (setupResetLog os.profile a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 48) (by cases os <;> decide)
  have p0 : s.rip = a.b.entry + 148 := h.pc
  have f0 := h.frame
  let u1 := inst148 s
  have loc : s.regs.rsp+48 = cell os.profile a.b 48 := by
    change s.regs.rsp+48 = _
    rw [h.sp]; rfl
  have r0 := at_inst148 (s := s) e f0 h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,9,[(.write,s.regs.rsp+48,8)]⟩] s u1 at r0
  rw [p0,loc] at r0
  obtain ⟨f1,mem⟩ := store_at e f0 (t := u1) (w := 1) wr (by rw [← loc];rfl)
  have pushed := bank.push (i := 48) (w := 1) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,saved]) mem
  have p1 : u1.rip = a.b.entry + 157 := by
    change s.rip + 9 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst157 u1
  have r1 := at_inst157 (s := u1) e f1 h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.rip = a.b.entry + 160 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst160 u2
  have r2 := at_inst160 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨u2.rip,4,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry + 164 := by
    change u2.rip + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst164 u3
  have r3 := at_inst164 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 169 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst169 u4
  have r4 := at_inst169 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry + 174 := by
    change u4.rip + 5 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst174 u5
  have r5 := at_inst174 (s := u5) e f5 h.live p5
  change Path engine os.profile a.b [⟨u5.rip,5,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.rip = a.b.entry + 179 := by
    change u5.rip + 5 = _
    rw [p5,BitVec.add_assoc]; rfl
  refine ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),⟨⟨f6,p6,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,
    h.connection,congrArg (· + 40) h.packet,?_,?_,?_⟩,?_⟩
  · change s.regs.rsp + 112 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp + 48 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp + 56 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 148)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 48,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 157)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 160)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 164)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 169)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 174)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def setupStopLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+434,9,[(.write,cell p b 48,8)]⟩,
   ⟨b.entry+443,3,[]⟩,
   ⟨b.entry+446,4,[]⟩,
   ⟨b.entry+450,5,[]⟩,
   ⟨b.entry+455,5,[]⟩,
   ⟨b.entry+460,5,[]⟩]

theorem setupStop (e : Loaded l a) (h : Active a s 434 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) :
    ∃ t, Path engine os.profile a.b (setupStopLog os.profile a.b) s t ∧
      BeforeGate a t .stop n m ∧ Scoped os.profile a.b (setupStopLog os.profile a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 48) (by cases os <;> decide)
  have p0 : s.rip = a.b.entry + 434 := h.pc
  have f0 := h.frame
  let u1 := inst434 s
  have loc : s.regs.rsp+48 = cell os.profile a.b 48 := by
    change s.regs.rsp+48 = _
    rw [h.sp]; rfl
  have r0 := at_inst434 (s := s) e f0 h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,9,[(.write,s.regs.rsp+48,8)]⟩] s u1 at r0
  rw [p0,loc] at r0
  obtain ⟨f1,mem⟩ := store_at e f0 (t := u1) (w := 1) wr (by rw [← loc];rfl)
  have pushed := bank.push (i := 48) (w := 1) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,saved]) mem
  have p1 : u1.rip = a.b.entry + 443 := by
    change s.rip + 9 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst443 u1
  have r1 := at_inst443 (s := u1) e f1 h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.rip = a.b.entry + 446 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst446 u2
  have r2 := at_inst446 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨u2.rip,4,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry + 450 := by
    change u2.rip + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst450 u3
  have r3 := at_inst450 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 455 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst455 u4
  have r4 := at_inst455 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry + 460 := by
    change u4.rip + 5 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst460 u5
  have r5 := at_inst460 (s := u5) e f5 h.live p5
  change Path engine os.profile a.b [⟨u5.rip,5,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.rip = a.b.entry + 465 := by
    change u5.rip + 5 = _
    rw [p5,BitVec.add_assoc]; rfl
  refine ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),⟨⟨f6,p6,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,
    h.connection,congrArg (· + 40) h.packet,?_,?_,?_⟩,?_⟩
  · change s.regs.rsp + 112 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp + 48 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp + 56 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 434)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 48,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 443)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 446)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 450)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 455)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 460)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def setupCreditLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+684,9,[(.write,cell p b 48,8)]⟩,
   ⟨b.entry+693,3,[]⟩,
   ⟨b.entry+696,4,[]⟩,
   ⟨b.entry+700,5,[]⟩,
   ⟨b.entry+705,5,[]⟩,
   ⟨b.entry+710,5,[]⟩]

theorem setupCredit (e : Loaded l a) (h : Active a s 684 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) :
    ∃ t, Path engine os.profile a.b (setupCreditLog os.profile a.b) s t ∧
      BeforeGate a t .credit n m ∧ Scoped os.profile a.b (setupCreditLog os.profile a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 48) (by cases os <;> decide)
  have p0 : s.rip = a.b.entry + 684 := h.pc
  have f0 := h.frame
  let u1 := inst684 s
  have loc : s.regs.rsp+48 = cell os.profile a.b 48 := by
    change s.regs.rsp+48 = _
    rw [h.sp]; rfl
  have r0 := at_inst684 (s := s) e f0 h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,9,[(.write,s.regs.rsp+48,8)]⟩] s u1 at r0
  rw [p0,loc] at r0
  obtain ⟨f1,mem⟩ := store_at e f0 (t := u1) (w := 1) wr (by rw [← loc];rfl)
  have pushed := bank.push (i := 48) (w := 1) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,saved]) mem
  have p1 : u1.rip = a.b.entry + 693 := by
    change s.rip + 9 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst693 u1
  have r1 := at_inst693 (s := u1) e f1 h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.rip = a.b.entry + 696 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst696 u2
  have r2 := at_inst696 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨u2.rip,4,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry + 700 := by
    change u2.rip + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst700 u3
  have r3 := at_inst700 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 705 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst705 u4
  have r4 := at_inst705 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry + 710 := by
    change u4.rip + 5 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst710 u5
  have r5 := at_inst710 (s := u5) e f5 h.live p5
  change Path engine os.profile a.b [⟨u5.rip,5,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.rip = a.b.entry + 715 := by
    change u5.rip + 5 = _
    rw [p5,BitVec.add_assoc]; rfl
  refine ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),⟨⟨f6,p6,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,
    h.connection,congrArg (· + 40) h.packet,?_,?_,?_⟩,?_⟩
  · change s.regs.rsp + 112 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp + 48 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp + 56 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 684)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 48,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 693)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 696)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 700)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 705)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 710)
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

end Quic.StreamOut.X86_64
