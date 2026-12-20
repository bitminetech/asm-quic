import Proofs.QuicStreamFrameARM64MoveSites


namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def moveLog (b : Buffers) : List Event :=
  [⟨b.entry+32,4,[]⟩,
   ⟨b.entry+36,4,[]⟩,
   ⟨b.entry+40,4,[]⟩,
   ⟨b.entry+44,4,[]⟩,
   ⟨b.entry+48,4,[]⟩,
   ⟨b.entry+52,4,[]⟩]

theorem moveScope (e : Loaded l a) : Scoped os.profile a.b (moveLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 32)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 36)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 40)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 44)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 48)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 52)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem moveArguments (e : Loaded l a) (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c
      (.step (firstEvent a.b) ::
        ((initLog os.profile a.b).map Observation.step ++ (moveLog a.b).map Observation.step)) a.initial t ∧
    Framed a t ∧ Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (initialSlots a.initial) ∧
    t.sp = a.b.fp os.profile ∧ t.pc = a.b.entry + 56 ∧
    reg t 27 = a.b.arena ∧ reg t 20 = a.b.stream ∧ reg t 22 = a.b.request ∧
    reg t 23 = a.b.packet ∧ reg t 21 = a.b.output ∧ reg t 25 = a.b.report ∧
    t.status = .Running ∧
    t.vregs = a.initial.vregs ∧ reg t 18 = reg a.initial 18 := by
  obtain ⟨u0,beg,f0,bank,sp,p0,arg0,arg1,arg2,arg3,arg4,arg5,live,vec,x18⟩ := prologue e c
  let u1 := inst32 u0
  have r0 := at_inst32 e f0 live p0
  change Path engine os.profile a.b [⟨a.b.entry + 32,4,[]⟩] u0 u1 at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 36 := by
    change u0.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst36 u1
  have r1 := at_inst36 e f1 live p1
  change Path engine os.profile a.b [⟨a.b.entry + 36,4,[]⟩] u1 u2 at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.pc = a.b.entry + 40 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst40 u2
  have r2 := at_inst40 e f2 live p2
  change Path engine os.profile a.b [⟨a.b.entry + 40,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 44 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst44 u3
  have r3 := at_inst44 e f3 live p3
  change Path engine os.profile a.b [⟨a.b.entry + 44,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 48 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst48 u4
  have r4 := at_inst48 e f4 live p4
  change Path engine os.profile a.b [⟨a.b.entry + 48,4,[]⟩] u4 u5 at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry + 52 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst52 u5
  have r5 := at_inst52 e f5 live p5
  change Path engine os.profile a.b [⟨a.b.entry + 52,4,[]⟩] u5 u6 at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.pc = a.b.entry + 56 := by
    change u5.pc + 4 = _
    rw [p5,BitVec.add_assoc]; rfl
  have tail : Path engine os.profile a.b (moveLog a.b) u0 u6 :=
    r0.append (r1.append (r2.append (r3.append (r4.append (r5)))))
  refine ⟨u6,.append beg (.block tail (moveScope e)),f6,bank,sp,p6,arg0,arg1,arg2,arg3,arg4,arg5,live,vec,x18⟩

end Quic.StreamFrame.ARM64
