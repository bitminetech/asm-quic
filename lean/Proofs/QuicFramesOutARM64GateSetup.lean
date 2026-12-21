import Proofs.QuicFramesOutGateContext
import Proofs.QuicFramesOutARM64GateSites
import Proofs.QuicFramesOutARM64Invoke

namespace Quic.FramesOut.ARM64
variable {ctx : Registered.GateContext}
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}

variable {n : Nat} {m : Bytes}

structure BeforeGate (a : Invocation os) (t : Arm64.State) (c : GateUse) (n : Nat) (m : Bytes) : Prop where
  active : Active a t (callOffset (gateCall c)) n
  bank : Installed os.profile a.b m (bytes t.mem) ((80,c.need.toBitVec)::dataSlots a)
  arg0 : reg t 0 = a.b.connection
  arg1 : reg t 1 = a.b.packet + 40
  arg2 : reg t 2 = gateSpace os.profile a.b
  arg3 : reg t 3 = localPtr os.profile a.b 48
  arg4 : reg t 4 = localPtr os.profile a.b 56

def gateStart : GateUse → Nat
  | .crypto => 580
  | .ping => 1080

def setupCryptoLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+580,4,[]⟩,
   ⟨b.entry+584,4,[(.write,cell p b 80,8)]⟩,
   ⟨b.entry+588,4,[]⟩,
   ⟨b.entry+592,4,[]⟩,
   ⟨b.entry+596,4,[]⟩,
   ⟨b.entry+600,4,[]⟩,
   ⟨b.entry+604,4,[]⟩]

theorem setupCrypto (e : Loaded l a) (h : Active a s 580 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)) :
    ∃ t, Path engine os.profile a.b (setupCryptoLog os.profile a.b) s t ∧
      BeforeGate a t .crypto n m ∧ Scoped os.profile a.b (setupCryptoLog os.profile a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 80) (by cases os <;> decide)
  have p0 : s.pc = a.b.entry + 580 := h.pc
  have f0 := h.frame
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst580 s
  have r0 := at_inst580 (s := s) e f0 h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+580,4,[]⟩] s u1 at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 584 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst584 u1
  have loc : u1.sp+80 = cell os.profile a.b 80 := by
    change s.sp+80 = _
    rw [h.sp]; rfl
  have r1 := at_inst584 (s := u1) e f1 h.live p1 al (f1.write e _ _ (by rw [loc];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+584,4,[(.write,u1.sp+80,8)]⟩] u1 u2 at r1
  rw [loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := 1) wr (by rw [← loc];rfl)
  have pushed := bank.push (i := 80) (w := 1) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem
  have p2 : u2.pc = a.b.entry + 588 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst588 u2
  have r2 := at_inst588 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+588,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 592 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst592 u3
  have r3 := at_inst592 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+592,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 596 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst596 u4
  have r4 := at_inst596 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+596,4,[]⟩] u4 u5 at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry + 600 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst600 u5
  have r5 := at_inst600 (s := u5) e f5 h.live p5
  change Path engine os.profile a.b [⟨a.b.entry+600,4,[]⟩] u5 u6 at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.pc = a.b.entry + 604 := by
    change u5.pc + 4 = _
    rw [p5,BitVec.add_assoc]; rfl
  let u7 := inst604 u6
  have r6 := at_inst604 (s := u6) e f6 h.live p6
  change Path engine os.profile a.b [⟨a.b.entry+604,4,[]⟩] u6 u7 at r6
  have f7 : Framed a u7 := f6
  have p7 : u7.pc = a.b.entry + 608 := by
    change u6.pc + 4 = _
    rw [p6,BitVec.add_assoc]; rfl
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),⟨⟨f7,p7,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,pushed,
    h.connection,congrArg (· + 40) h.packet,?_,?_,?_⟩,?_⟩
  · change reg s 26 = _
    rw [h.sprec];cases os <;> rfl
  · change s.sp + 80 = _
    rw [h.sp];cases os <;> rfl
  · change s.sp + 88 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 580)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 584)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 80,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 588)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 592)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 596)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 600)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 604)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def setupPingLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1080,4,[]⟩,
   ⟨b.entry+1084,4,[(.write,cell p b 80,8)]⟩,
   ⟨b.entry+1088,4,[]⟩,
   ⟨b.entry+1092,4,[]⟩,
   ⟨b.entry+1096,4,[]⟩,
   ⟨b.entry+1100,4,[]⟩,
   ⟨b.entry+1104,4,[]⟩]

theorem setupPing (e : Loaded l a) (h : Active a s 1080 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)) :
    ∃ t, Path engine os.profile a.b (setupPingLog os.profile a.b) s t ∧
      BeforeGate a t .ping n m ∧ Scoped os.profile a.b (setupPingLog os.profile a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 80) (by cases os <;> decide)
  have p0 : s.pc = a.b.entry + 1080 := h.pc
  have f0 := h.frame
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst1080 s
  have r0 := at_inst1080 (s := s) e f0 h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+1080,4,[]⟩] s u1 at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 1084 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst1084 u1
  have loc : u1.sp+80 = cell os.profile a.b 80 := by
    change s.sp+80 = _
    rw [h.sp]; rfl
  have r1 := at_inst1084 (s := u1) e f1 h.live p1 al (f1.write e _ _ (by rw [loc];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+1084,4,[(.write,u1.sp+80,8)]⟩] u1 u2 at r1
  rw [loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := 0) wr (by rw [← loc];rfl)
  have pushed := bank.push (i := 80) (w := 0) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem
  have p2 : u2.pc = a.b.entry + 1088 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst1088 u2
  have r2 := at_inst1088 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+1088,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 1092 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst1092 u3
  have r3 := at_inst1092 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+1092,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 1096 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst1096 u4
  have r4 := at_inst1096 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+1096,4,[]⟩] u4 u5 at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry + 1100 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst1100 u5
  have r5 := at_inst1100 (s := u5) e f5 h.live p5
  change Path engine os.profile a.b [⟨a.b.entry+1100,4,[]⟩] u5 u6 at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.pc = a.b.entry + 1104 := by
    change u5.pc + 4 = _
    rw [p5,BitVec.add_assoc]; rfl
  let u7 := inst1104 u6
  have r6 := at_inst1104 (s := u6) e f6 h.live p6
  change Path engine os.profile a.b [⟨a.b.entry+1104,4,[]⟩] u6 u7 at r6
  have f7 : Framed a u7 := f6
  have p7 : u7.pc = a.b.entry + 1108 := by
    change u6.pc + 4 = _
    rw [p6,BitVec.add_assoc]; rfl
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),⟨⟨f7,p7,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,pushed,
    h.connection,congrArg (· + 40) h.packet,?_,?_,?_⟩,?_⟩
  · change reg s 26 = _
    rw [h.sprec];cases os <;> rfl
  · change s.sp + 80 = _
    rw [h.sp];cases os <;> rfl
  · change s.sp + 88 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 1080)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1084)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 80,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 1088)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1092)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1096)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1100)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1104)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def gateSetupLog (p : Profile) (b : Buffers) : GateUse → List Event
  | .crypto => setupCryptoLog p b
  | .ping => setupPingLog p b

theorem gateSetup (e : Loaded l a) (c : GateUse)
    (h : Active a s (gateStart c) n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)) :
    ∃ t, Path engine os.profile a.b (gateSetupLog os.profile a.b c) s t ∧
      BeforeGate a t c n m ∧ Scoped os.profile a.b (gateSetupLog os.profile a.b c) := by
  cases c
  · exact setupCrypto e h bank
  · exact setupPing e h bank

end Quic.FramesOut.ARM64
