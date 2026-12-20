import Proofs.QuicAppFramesGateContext
import Proofs.QuicAppFramesARM64GateSites
import Proofs.QuicAppFramesARM64Invoke

namespace Quic.AppFrames.ARM64
variable {ctx : Registered.GateContext}
open Quic.Baseline Quic.AppFrames.Registered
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
  bank : Installed os.profile a.b m (bytes t.mem) ((48,c.need.toBitVec)::controlSlots a)
  arg0 : reg t 0 = a.b.connection
  arg1 : reg t 1 = a.b.packet + 40
  arg2 : reg t 2 = gateSpace os.profile a.b
  arg3 : reg t 3 = localPtr os.profile a.b 48
  arg4 : reg t 4 = localPtr os.profile a.b 56
  sequence : c = .retire → reg t 24 = a.b.q.sequence.toBitVec

def gateStart : Control → Nat
  | .done => 100
  | .response => 212
  | .retire => 312
  | .data => 468
  | .streams => 628

def setupDoneLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+100,4,[]⟩,
   ⟨b.entry+104,4,[(.write,cell p b 48,8)]⟩,
   ⟨b.entry+108,4,[]⟩,
   ⟨b.entry+112,4,[]⟩,
   ⟨b.entry+116,4,[]⟩,
   ⟨b.entry+120,4,[]⟩,
   ⟨b.entry+124,4,[]⟩]

theorem setupDone (e : Loaded l a) (h : Active a s 100 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) :
    ∃ t, Path engine os.profile a.b (setupDoneLog os.profile a.b) s t ∧
      BeforeGate a t .done n m ∧ Scoped os.profile a.b (setupDoneLog os.profile a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 48) (by cases os <;> decide)
  have p0 : s.pc = a.b.entry + 100 := h.pc
  have f0 := h.frame
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst100 s
  have r0 := at_inst100 (s := s) e f0 h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+100,4,[]⟩] s u1 at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 104 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst104 u1
  have loc : u1.sp+48 = cell os.profile a.b 48 := by
    change s.sp+48 = _
    rw [h.sp]; rfl
  have r1 := at_inst104 (s := u1) e f1 h.live p1 al (f1.write e _ _ (by rw [loc];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+104,4,[(.write,u1.sp+48,8)]⟩] u1 u2 at r1
  rw [loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := 1) wr (by rw [← loc];rfl)
  have pushed := bank.push (i := 48) (w := 1) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem
  have p2 : u2.pc = a.b.entry + 108 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst108 u2
  have r2 := at_inst108 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+108,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 112 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst112 u3
  have r3 := at_inst112 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+112,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 116 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst116 u4
  have r4 := at_inst116 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+116,4,[]⟩] u4 u5 at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry + 120 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst120 u5
  have r5 := at_inst120 (s := u5) e f5 h.live p5
  change Path engine os.profile a.b [⟨a.b.entry+120,4,[]⟩] u5 u6 at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.pc = a.b.entry + 124 := by
    change u5.pc + 4 = _
    rw [p5,BitVec.add_assoc]; rfl
  let u7 := inst124 u6
  have r6 := at_inst124 (s := u6) e f6 h.live p6
  change Path engine os.profile a.b [⟨a.b.entry+124,4,[]⟩] u6 u7 at r6
  have f7 : Framed a u7 := f6
  have p7 : u7.pc = a.b.entry + 128 := by
    change u6.pc + 4 = _
    rw [p6,BitVec.add_assoc]; rfl
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),⟨⟨f7,p7,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,pushed,
    h.connection,congrArg (· + 40) h.packet,?_,?_,?_,by intro eq; cases eq⟩,?_⟩
  · change reg s 26 = _
    rw [h.space];cases os <;> rfl
  · change s.sp + 48 = _
    rw [h.sp];cases os <;> rfl
  · change s.sp + 56 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 100)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 104)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 48,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 108)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 112)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 116)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 120)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 124)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def setupResponseLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+212,4,[]⟩,
   ⟨b.entry+216,4,[(.write,cell p b 48,8)]⟩,
   ⟨b.entry+220,4,[]⟩,
   ⟨b.entry+224,4,[]⟩,
   ⟨b.entry+228,4,[]⟩,
   ⟨b.entry+232,4,[]⟩,
   ⟨b.entry+236,4,[]⟩]

theorem setupResponse (e : Loaded l a) (h : Active a s 212 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) :
    ∃ t, Path engine os.profile a.b (setupResponseLog os.profile a.b) s t ∧
      BeforeGate a t .response n m ∧ Scoped os.profile a.b (setupResponseLog os.profile a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 48) (by cases os <;> decide)
  have p0 : s.pc = a.b.entry + 212 := h.pc
  have f0 := h.frame
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst212 s
  have r0 := at_inst212 (s := s) e f0 h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+212,4,[]⟩] s u1 at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 216 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst216 u1
  have loc : u1.sp+48 = cell os.profile a.b 48 := by
    change s.sp+48 = _
    rw [h.sp]; rfl
  have r1 := at_inst216 (s := u1) e f1 h.live p1 al (f1.write e _ _ (by rw [loc];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+216,4,[(.write,u1.sp+48,8)]⟩] u1 u2 at r1
  rw [loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := 0) wr (by rw [← loc];rfl)
  have pushed := bank.push (i := 48) (w := 0) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem
  have p2 : u2.pc = a.b.entry + 220 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst220 u2
  have r2 := at_inst220 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+220,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 224 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst224 u3
  have r3 := at_inst224 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+224,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 228 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst228 u4
  have r4 := at_inst228 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+228,4,[]⟩] u4 u5 at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry + 232 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst232 u5
  have r5 := at_inst232 (s := u5) e f5 h.live p5
  change Path engine os.profile a.b [⟨a.b.entry+232,4,[]⟩] u5 u6 at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.pc = a.b.entry + 236 := by
    change u5.pc + 4 = _
    rw [p5,BitVec.add_assoc]; rfl
  let u7 := inst236 u6
  have r6 := at_inst236 (s := u6) e f6 h.live p6
  change Path engine os.profile a.b [⟨a.b.entry+236,4,[]⟩] u6 u7 at r6
  have f7 : Framed a u7 := f6
  have p7 : u7.pc = a.b.entry + 240 := by
    change u6.pc + 4 = _
    rw [p6,BitVec.add_assoc]; rfl
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),⟨⟨f7,p7,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,pushed,
    h.connection,congrArg (· + 40) h.packet,?_,?_,?_,by intro eq; cases eq⟩,?_⟩
  · change reg s 26 = _
    rw [h.space];cases os <;> rfl
  · change s.sp + 48 = _
    rw [h.sp];cases os <;> rfl
  · change s.sp + 56 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 212)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 216)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 48,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 220)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 224)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 228)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 232)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 236)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def setupRetireLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+312,4,[]⟩,
   ⟨b.entry+316,4,[(.write,cell p b 48,8)]⟩,
   ⟨b.entry+320,4,[]⟩,
   ⟨b.entry+324,4,[]⟩,
   ⟨b.entry+328,4,[]⟩,
   ⟨b.entry+332,4,[]⟩,
   ⟨b.entry+336,4,[]⟩]

theorem setupRetire (e : Loaded l a) (h : Active a s 312 n)
    (seqAt : Control.retire = .retire → reg s 24 = a.b.q.sequence.toBitVec)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) :
    ∃ t, Path engine os.profile a.b (setupRetireLog os.profile a.b) s t ∧
      BeforeGate a t .retire n m ∧ Scoped os.profile a.b (setupRetireLog os.profile a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 48) (by cases os <;> decide)
  have p0 : s.pc = a.b.entry + 312 := h.pc
  have f0 := h.frame
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst312 s
  have r0 := at_inst312 (s := s) e f0 h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+312,4,[]⟩] s u1 at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 316 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst316 u1
  have loc : u1.sp+48 = cell os.profile a.b 48 := by
    change s.sp+48 = _
    rw [h.sp]; rfl
  have r1 := at_inst316 (s := u1) e f1 h.live p1 al (f1.write e _ _ (by rw [loc];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+316,4,[(.write,u1.sp+48,8)]⟩] u1 u2 at r1
  rw [loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := 1) wr (by rw [← loc];rfl)
  have pushed := bank.push (i := 48) (w := 1) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem
  have p2 : u2.pc = a.b.entry + 320 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst320 u2
  have r2 := at_inst320 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+320,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 324 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst324 u3
  have r3 := at_inst324 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+324,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 328 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst328 u4
  have r4 := at_inst328 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+328,4,[]⟩] u4 u5 at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry + 332 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst332 u5
  have r5 := at_inst332 (s := u5) e f5 h.live p5
  change Path engine os.profile a.b [⟨a.b.entry+332,4,[]⟩] u5 u6 at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.pc = a.b.entry + 336 := by
    change u5.pc + 4 = _
    rw [p5,BitVec.add_assoc]; rfl
  let u7 := inst336 u6
  have r6 := at_inst336 (s := u6) e f6 h.live p6
  change Path engine os.profile a.b [⟨a.b.entry+336,4,[]⟩] u6 u7 at r6
  have f7 : Framed a u7 := f6
  have p7 : u7.pc = a.b.entry + 340 := by
    change u6.pc + 4 = _
    rw [p6,BitVec.add_assoc]; rfl
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),⟨⟨f7,p7,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,pushed,
    h.connection,congrArg (· + 40) h.packet,?_,?_,?_,seqAt⟩,?_⟩
  · change reg s 26 = _
    rw [h.space];cases os <;> rfl
  · change s.sp + 48 = _
    rw [h.sp];cases os <;> rfl
  · change s.sp + 56 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 312)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 316)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 48,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 320)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 324)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 328)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 332)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 336)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def setupDataLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+468,4,[]⟩,
   ⟨b.entry+472,4,[(.write,cell p b 48,8)]⟩,
   ⟨b.entry+476,4,[]⟩,
   ⟨b.entry+480,4,[]⟩,
   ⟨b.entry+484,4,[]⟩,
   ⟨b.entry+488,4,[]⟩,
   ⟨b.entry+492,4,[]⟩]

theorem setupData (e : Loaded l a) (h : Active a s 468 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) :
    ∃ t, Path engine os.profile a.b (setupDataLog os.profile a.b) s t ∧
      BeforeGate a t .data n m ∧ Scoped os.profile a.b (setupDataLog os.profile a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 48) (by cases os <;> decide)
  have p0 : s.pc = a.b.entry + 468 := h.pc
  have f0 := h.frame
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst468 s
  have r0 := at_inst468 (s := s) e f0 h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+468,4,[]⟩] s u1 at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 472 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst472 u1
  have loc : u1.sp+48 = cell os.profile a.b 48 := by
    change s.sp+48 = _
    rw [h.sp]; rfl
  have r1 := at_inst472 (s := u1) e f1 h.live p1 al (f1.write e _ _ (by rw [loc];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+472,4,[(.write,u1.sp+48,8)]⟩] u1 u2 at r1
  rw [loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := 1) wr (by rw [← loc];rfl)
  have pushed := bank.push (i := 48) (w := 1) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem
  have p2 : u2.pc = a.b.entry + 476 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst476 u2
  have r2 := at_inst476 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+476,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 480 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst480 u3
  have r3 := at_inst480 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+480,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 484 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst484 u4
  have r4 := at_inst484 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+484,4,[]⟩] u4 u5 at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry + 488 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst488 u5
  have r5 := at_inst488 (s := u5) e f5 h.live p5
  change Path engine os.profile a.b [⟨a.b.entry+488,4,[]⟩] u5 u6 at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.pc = a.b.entry + 492 := by
    change u5.pc + 4 = _
    rw [p5,BitVec.add_assoc]; rfl
  let u7 := inst492 u6
  have r6 := at_inst492 (s := u6) e f6 h.live p6
  change Path engine os.profile a.b [⟨a.b.entry+492,4,[]⟩] u6 u7 at r6
  have f7 : Framed a u7 := f6
  have p7 : u7.pc = a.b.entry + 496 := by
    change u6.pc + 4 = _
    rw [p6,BitVec.add_assoc]; rfl
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),⟨⟨f7,p7,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,pushed,
    h.connection,congrArg (· + 40) h.packet,?_,?_,?_,by intro eq; cases eq⟩,?_⟩
  · change reg s 26 = _
    rw [h.space];cases os <;> rfl
  · change s.sp + 48 = _
    rw [h.sp];cases os <;> rfl
  · change s.sp + 56 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 468)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 472)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 48,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 476)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 480)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 484)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 488)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 492)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def setupStreamsLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+628,4,[]⟩,
   ⟨b.entry+632,4,[(.write,cell p b 48,8)]⟩,
   ⟨b.entry+636,4,[]⟩,
   ⟨b.entry+640,4,[]⟩,
   ⟨b.entry+644,4,[]⟩,
   ⟨b.entry+648,4,[]⟩,
   ⟨b.entry+652,4,[]⟩]

theorem setupStreams (e : Loaded l a) (h : Active a s 628 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) :
    ∃ t, Path engine os.profile a.b (setupStreamsLog os.profile a.b) s t ∧
      BeforeGate a t .streams n m ∧ Scoped os.profile a.b (setupStreamsLog os.profile a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 48) (by cases os <;> decide)
  have p0 : s.pc = a.b.entry + 628 := h.pc
  have f0 := h.frame
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst628 s
  have r0 := at_inst628 (s := s) e f0 h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+628,4,[]⟩] s u1 at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 632 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst632 u1
  have loc : u1.sp+48 = cell os.profile a.b 48 := by
    change s.sp+48 = _
    rw [h.sp]; rfl
  have r1 := at_inst632 (s := u1) e f1 h.live p1 al (f1.write e _ _ (by rw [loc];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+632,4,[(.write,u1.sp+48,8)]⟩] u1 u2 at r1
  rw [loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := 1) wr (by rw [← loc];rfl)
  have pushed := bank.push (i := 48) (w := 1) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem
  have p2 : u2.pc = a.b.entry + 636 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst636 u2
  have r2 := at_inst636 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+636,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 640 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst640 u3
  have r3 := at_inst640 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+640,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 644 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst644 u4
  have r4 := at_inst644 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+644,4,[]⟩] u4 u5 at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry + 648 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst648 u5
  have r5 := at_inst648 (s := u5) e f5 h.live p5
  change Path engine os.profile a.b [⟨a.b.entry+648,4,[]⟩] u5 u6 at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.pc = a.b.entry + 652 := by
    change u5.pc + 4 = _
    rw [p5,BitVec.add_assoc]; rfl
  let u7 := inst652 u6
  have r6 := at_inst652 (s := u6) e f6 h.live p6
  change Path engine os.profile a.b [⟨a.b.entry+652,4,[]⟩] u6 u7 at r6
  have f7 : Framed a u7 := f6
  have p7 : u7.pc = a.b.entry + 656 := by
    change u6.pc + 4 = _
    rw [p6,BitVec.add_assoc]; rfl
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),⟨⟨f7,p7,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,pushed,
    h.connection,congrArg (· + 40) h.packet,?_,?_,?_,by intro eq; cases eq⟩,?_⟩
  · change reg s 26 = _
    rw [h.space];cases os <;> rfl
  · change s.sp + 48 = _
    rw [h.sp];cases os <;> rfl
  · change s.sp + 56 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 628)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 632)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 48,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 636)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 640)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 644)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 648)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 652)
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
    (seqAt : c = .retire → reg s 24 = a.b.q.sequence.toBitVec)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) :
    ∃ t, Path engine os.profile a.b (gateSetupLog os.profile a.b c) s t ∧
      BeforeGate a t c n m ∧ Scoped os.profile a.b (gateSetupLog os.profile a.b c) := by
  cases c
  · exact setupDone e h bank
  · exact setupResponse e h bank
  · exact setupRetire e h seqAt bank
  · exact setupData e h bank
  · exact setupStreams e h bank

end Quic.AppFrames.ARM64
