import Proofs.QuicAppFramesGateContext
import Proofs.QuicAppFramesX86GateSites
import Proofs.QuicAppFramesX86Invoke

namespace Quic.AppFrames.X86_64
variable {ctx : Registered.GateContext}
open X86
open Quic.Baseline Quic.AppFrames.Registered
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
  bank : Installed os.profile a.b m (bytes t.mem) ((48,c.need.toBitVec)::gateSlots a c)
  arg0 : t.regs.rdi = a.b.connection
  arg1 : t.regs.rsi = a.b.packet + 40
  arg2 : t.regs.rdx = gateSpace os.profile a.b
  arg3 : t.regs.rcx = localPtr os.profile a.b 48
  arg4 : t.regs.r8 = localPtr os.profile a.b 56

def gateStart : Control → Nat
  | .done => 83
  | .response => 204
  | .retire => 326
  | .data => 515
  | .streams => 700

def setupDoneLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+83,9,[(.write,cell p b 48,8)]⟩,
   ⟨b.entry+92,3,[]⟩,
   ⟨b.entry+95,4,[]⟩,
   ⟨b.entry+99,5,[]⟩,
   ⟨b.entry+104,5,[]⟩,
   ⟨b.entry+109,5,[]⟩]

theorem setupDone (e : Loaded l a) (h : Active a s 83 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) :
    ∃ t, Path engine os.profile a.b (setupDoneLog os.profile a.b) s t ∧
      BeforeGate a t .done n m ∧ Scoped os.profile a.b (setupDoneLog os.profile a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 48) (by cases os <;> decide)
  have p0 : s.rip = a.b.entry + 83 := h.pc
  have f0 := h.frame
  let u1 := inst83 s
  have loc : s.regs.rsp+48 = cell os.profile a.b 48 := by
    change s.regs.rsp+48 = _
    rw [h.sp]; rfl
  have r0 := at_inst83 (s := s) e f0 h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,9,[(.write,s.regs.rsp+48,8)]⟩] s u1 at r0
  rw [p0,loc] at r0
  obtain ⟨f1,mem⟩ := store_at e f0 (t := u1) (w := 1) wr (by rw [← loc];rfl)
  have pushed := bank.push (i := 48) (w := 1) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem
  have p1 : u1.rip = a.b.entry + 92 := by
    change s.rip + 9 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst92 u1
  have r1 := at_inst92 (s := u1) e f1 h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.rip = a.b.entry + 95 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst95 u2
  have r2 := at_inst95 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨u2.rip,4,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry + 99 := by
    change u2.rip + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst99 u3
  have r3 := at_inst99 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 104 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst104 u4
  have r4 := at_inst104 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry + 109 := by
    change u4.rip + 5 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst109 u5
  have r5 := at_inst109 (s := u5) e f5 h.live p5
  change Path engine os.profile a.b [⟨u5.rip,5,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.rip = a.b.entry + 114 := by
    change u5.rip + 5 = _
    rw [p5,BitVec.add_assoc]; rfl
  refine ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),⟨⟨f6,p6,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,
    h.connection,congrArg (· + 40) h.packet,?_,?_,?_⟩,?_⟩
  · change s.regs.rsp + 112 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp + 48 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp + 56 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 83)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 48,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 92)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 95)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 99)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 104)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 109)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def setupResponseLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+204,9,[(.write,cell p b 48,8)]⟩,
   ⟨b.entry+213,3,[]⟩,
   ⟨b.entry+216,4,[]⟩,
   ⟨b.entry+220,5,[]⟩,
   ⟨b.entry+225,5,[]⟩,
   ⟨b.entry+230,5,[]⟩]

theorem setupResponse (e : Loaded l a) (h : Active a s 204 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) :
    ∃ t, Path engine os.profile a.b (setupResponseLog os.profile a.b) s t ∧
      BeforeGate a t .response n m ∧ Scoped os.profile a.b (setupResponseLog os.profile a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 48) (by cases os <;> decide)
  have p0 : s.rip = a.b.entry + 204 := h.pc
  have f0 := h.frame
  let u1 := inst204 s
  have loc : s.regs.rsp+48 = cell os.profile a.b 48 := by
    change s.regs.rsp+48 = _
    rw [h.sp]; rfl
  have r0 := at_inst204 (s := s) e f0 h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,9,[(.write,s.regs.rsp+48,8)]⟩] s u1 at r0
  rw [p0,loc] at r0
  obtain ⟨f1,mem⟩ := store_at e f0 (t := u1) (w := 0) wr (by rw [← loc];rfl)
  have pushed := bank.push (i := 48) (w := 0) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem
  have p1 : u1.rip = a.b.entry + 213 := by
    change s.rip + 9 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst213 u1
  have r1 := at_inst213 (s := u1) e f1 h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.rip = a.b.entry + 216 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst216 u2
  have r2 := at_inst216 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨u2.rip,4,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry + 220 := by
    change u2.rip + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst220 u3
  have r3 := at_inst220 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 225 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst225 u4
  have r4 := at_inst225 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry + 230 := by
    change u4.rip + 5 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst230 u5
  have r5 := at_inst230 (s := u5) e f5 h.live p5
  change Path engine os.profile a.b [⟨u5.rip,5,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.rip = a.b.entry + 235 := by
    change u5.rip + 5 = _
    rw [p5,BitVec.add_assoc]; rfl
  refine ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),⟨⟨f6,p6,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,
    h.connection,congrArg (· + 40) h.packet,?_,?_,?_⟩,?_⟩
  · change s.regs.rsp + 112 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp + 48 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp + 56 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 204)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 48,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 213)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 216)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 220)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 225)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 230)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def setupRetireLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+326,9,[(.write,cell p b 48,8)]⟩,
   ⟨b.entry+335,3,[]⟩,
   ⟨b.entry+338,4,[]⟩,
   ⟨b.entry+342,5,[]⟩,
   ⟨b.entry+347,5,[]⟩,
   ⟨b.entry+352,5,[]⟩]

theorem setupRetire (e : Loaded l a) (h : Active a s 326 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (gateSlots a .retire)) :
    ∃ t, Path engine os.profile a.b (setupRetireLog os.profile a.b) s t ∧
      BeforeGate a t .retire n m ∧ Scoped os.profile a.b (setupRetireLog os.profile a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 48) (by cases os <;> decide)
  have p0 : s.rip = a.b.entry + 326 := h.pc
  have f0 := h.frame
  let u1 := inst326 s
  have loc : s.regs.rsp+48 = cell os.profile a.b 48 := by
    change s.regs.rsp+48 = _
    rw [h.sp]; rfl
  have r0 := at_inst326 (s := s) e f0 h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,9,[(.write,s.regs.rsp+48,8)]⟩] s u1 at r0
  rw [p0,loc] at r0
  obtain ⟨f1,mem⟩ := store_at e f0 (t := u1) (w := 1) wr (by rw [← loc];rfl)
  have pushed := bank.push (i := 48) (w := 1) g
    (by cases os <;> decide) (by decide) (by simp [gateSlots,controlSlots,dataSlots,saved]) mem
  have p1 : u1.rip = a.b.entry + 335 := by
    change s.rip + 9 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst335 u1
  have r1 := at_inst335 (s := u1) e f1 h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.rip = a.b.entry + 338 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst338 u2
  have r2 := at_inst338 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨u2.rip,4,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry + 342 := by
    change u2.rip + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst342 u3
  have r3 := at_inst342 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 347 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst347 u4
  have r4 := at_inst347 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry + 352 := by
    change u4.rip + 5 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst352 u5
  have r5 := at_inst352 (s := u5) e f5 h.live p5
  change Path engine os.profile a.b [⟨u5.rip,5,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.rip = a.b.entry + 357 := by
    change u5.rip + 5 = _
    rw [p5,BitVec.add_assoc]; rfl
  refine ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),⟨⟨f6,p6,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,
    h.connection,congrArg (· + 40) h.packet,?_,?_,?_⟩,?_⟩
  · change s.regs.rsp + 112 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp + 48 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp + 56 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 326)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 48,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 335)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 338)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 342)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 347)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 352)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def setupDataLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+515,9,[(.write,cell p b 48,8)]⟩,
   ⟨b.entry+524,3,[]⟩,
   ⟨b.entry+527,4,[]⟩,
   ⟨b.entry+531,5,[]⟩,
   ⟨b.entry+536,5,[]⟩,
   ⟨b.entry+541,5,[]⟩]

theorem setupData (e : Loaded l a) (h : Active a s 515 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) :
    ∃ t, Path engine os.profile a.b (setupDataLog os.profile a.b) s t ∧
      BeforeGate a t .data n m ∧ Scoped os.profile a.b (setupDataLog os.profile a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 48) (by cases os <;> decide)
  have p0 : s.rip = a.b.entry + 515 := h.pc
  have f0 := h.frame
  let u1 := inst515 s
  have loc : s.regs.rsp+48 = cell os.profile a.b 48 := by
    change s.regs.rsp+48 = _
    rw [h.sp]; rfl
  have r0 := at_inst515 (s := s) e f0 h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,9,[(.write,s.regs.rsp+48,8)]⟩] s u1 at r0
  rw [p0,loc] at r0
  obtain ⟨f1,mem⟩ := store_at e f0 (t := u1) (w := 1) wr (by rw [← loc];rfl)
  have pushed := bank.push (i := 48) (w := 1) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem
  have p1 : u1.rip = a.b.entry + 524 := by
    change s.rip + 9 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst524 u1
  have r1 := at_inst524 (s := u1) e f1 h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.rip = a.b.entry + 527 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst527 u2
  have r2 := at_inst527 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨u2.rip,4,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry + 531 := by
    change u2.rip + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst531 u3
  have r3 := at_inst531 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 536 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst536 u4
  have r4 := at_inst536 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry + 541 := by
    change u4.rip + 5 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst541 u5
  have r5 := at_inst541 (s := u5) e f5 h.live p5
  change Path engine os.profile a.b [⟨u5.rip,5,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.rip = a.b.entry + 546 := by
    change u5.rip + 5 = _
    rw [p5,BitVec.add_assoc]; rfl
  refine ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),⟨⟨f6,p6,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,
    h.connection,congrArg (· + 40) h.packet,?_,?_,?_⟩,?_⟩
  · change s.regs.rsp + 112 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp + 48 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp + 56 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 515)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 48,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 524)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 527)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 531)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 536)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 541)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def setupStreamsLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+700,9,[(.write,cell p b 48,8)]⟩,
   ⟨b.entry+709,3,[]⟩,
   ⟨b.entry+712,4,[]⟩,
   ⟨b.entry+716,5,[]⟩,
   ⟨b.entry+721,5,[]⟩,
   ⟨b.entry+726,5,[]⟩]

theorem setupStreams (e : Loaded l a) (h : Active a s 700 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) :
    ∃ t, Path engine os.profile a.b (setupStreamsLog os.profile a.b) s t ∧
      BeforeGate a t .streams n m ∧ Scoped os.profile a.b (setupStreamsLog os.profile a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 48) (by cases os <;> decide)
  have p0 : s.rip = a.b.entry + 700 := h.pc
  have f0 := h.frame
  let u1 := inst700 s
  have loc : s.regs.rsp+48 = cell os.profile a.b 48 := by
    change s.regs.rsp+48 = _
    rw [h.sp]; rfl
  have r0 := at_inst700 (s := s) e f0 h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,9,[(.write,s.regs.rsp+48,8)]⟩] s u1 at r0
  rw [p0,loc] at r0
  obtain ⟨f1,mem⟩ := store_at e f0 (t := u1) (w := 1) wr (by rw [← loc];rfl)
  have pushed := bank.push (i := 48) (w := 1) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem
  have p1 : u1.rip = a.b.entry + 709 := by
    change s.rip + 9 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst709 u1
  have r1 := at_inst709 (s := u1) e f1 h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.rip = a.b.entry + 712 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst712 u2
  have r2 := at_inst712 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨u2.rip,4,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry + 716 := by
    change u2.rip + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst716 u3
  have r3 := at_inst716 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 721 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst721 u4
  have r4 := at_inst721 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry + 726 := by
    change u4.rip + 5 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst726 u5
  have r5 := at_inst726 (s := u5) e f5 h.live p5
  change Path engine os.profile a.b [⟨u5.rip,5,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.rip = a.b.entry + 731 := by
    change u5.rip + 5 = _
    rw [p5,BitVec.add_assoc]; rfl
  refine ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),⟨⟨f6,p6,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,
    h.connection,congrArg (· + 40) h.packet,?_,?_,?_⟩,?_⟩
  · change s.regs.rsp + 112 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp + 48 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp + 56 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 700)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 48,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 709)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 712)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 716)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 721)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 726)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def gateSetupLog (p : Profile) (b : Buffers) : Control → List Event
  | .done => setupDoneLog p b
  | .response => setupResponseLog p b
  | .retire => setupRetireLog p b
  | .data => setupDataLog p b
  | .streams => setupStreamsLog p b

theorem gateSetup (e : Loaded l a) (c : Control)
    (h : Active a s (gateStart c) n)
    (bank : Installed os.profile a.b m (bytes s.mem) (gateSlots a c)) :
    ∃ t, Path engine os.profile a.b (gateSetupLog os.profile a.b c) s t ∧
      BeforeGate a t c n m ∧ Scoped os.profile a.b (gateSetupLog os.profile a.b c) := by
  cases c
  · exact setupDone e h bank
  · exact setupResponse e h bank
  · exact setupRetire e h bank
  · exact setupData e h bank
  · exact setupStreams e h bank

end Quic.AppFrames.X86_64
