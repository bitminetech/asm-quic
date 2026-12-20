import Proofs.QuicStreamFrameX86MoveSites


namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def moveLog (b : Buffers) : List Event :=
  [⟨b.entry+17,3,[]⟩,
   ⟨b.entry+20,3,[]⟩,
   ⟨b.entry+23,3,[]⟩,
   ⟨b.entry+26,3,[]⟩,
   ⟨b.entry+29,3,[]⟩,
   ⟨b.entry+32,3,[]⟩]

theorem moveScope (e : Loaded l a) : Scoped os.profile a.b (moveLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 17)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 20)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 23)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 26)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 29)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 32)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem moveArguments (e : Loaded l a) (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c
      (.step (firstEvent a.b) ::
        ((initLog os.profile a.b).map Observation.step ++ (moveLog a.b).map Observation.step)) a.initial t ∧
    Framed a t ∧ Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (initialSlots a.initial) ∧
    t.regs.rsp = a.b.fp os.profile ∧ t.rip = a.b.entry + 35 ∧
    t.regs.r15 = a.b.arena ∧ t.regs.rbp = a.b.stream ∧ t.regs.r13 = a.b.request ∧
    t.regs.rbx = a.b.packet ∧ t.regs.r12 = a.b.output ∧ t.regs.r14 = a.b.report ∧
    t.ms = none ∧ t.flags.df = false ∧
    Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient a.initial := by
  obtain ⟨u0,beg,f0,bank,sp,p0,arg0,arg1,arg2,arg3,arg4,arg5,live,df,amb⟩ := prologue e c
  let u1 := inst17 u0
  have r0 := at_inst17 e f0 live p0
  change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.rip = a.b.entry + 20 := by
    change u0.rip + 3 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst20 u1
  have r1 := at_inst20 e f1 live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.rip = a.b.entry + 23 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst23 u2
  have r2 := at_inst23 e f2 live p2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry + 26 := by
    change u2.rip + 3 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst26 u3
  have r3 := at_inst26 e f3 live p3
  change Path engine os.profile a.b [⟨u3.rip,3,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 29 := by
    change u3.rip + 3 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst29 u4
  have r4 := at_inst29 e f4 live p4
  change Path engine os.profile a.b [⟨u4.rip,3,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry + 32 := by
    change u4.rip + 3 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst32 u5
  have r5 := at_inst32 e f5 live p5
  change Path engine os.profile a.b [⟨u5.rip,3,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.rip = a.b.entry + 35 := by
    change u5.rip + 3 = _
    rw [p5,BitVec.add_assoc]; rfl
  have tail : Path engine os.profile a.b (moveLog a.b) u0 u6 :=
    r0.append (r1.append (r2.append (r3.append (r4.append (r5)))))
  refine ⟨u6,.append beg (.block tail (moveScope e)),f6,bank,sp,p6,arg0,arg1,arg2,arg3,arg4,arg5,live,df,amb⟩

end Quic.StreamFrame.X86_64
