import Proofs.QuicStreamTellOpenMode
import Proofs.QuicStreamTellARM64QueryRoom
import Proofs.QuicStreamTellARM64Deferred

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

open Arm64
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

private theorem sameID (x : Address) :
    ConditionHolds .EQ (AddWithCarry64 x 1 false).2 = decide (x = -1) := by
  change (((0#65 + (1#65 + x.setWidth 65)).setWidth 64) == 0#64) = _
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,BitVec.toNat_add,
    BitVec.toNat_setWidth,BitVec.toNat_neg,BitVec.toNat_ofNat,
    show (1 : BitVec 64).toNat = 1 by rfl]
  omega

def ordinaryLog (b : Buffers) : List Event :=
  [⟨b.entry+64,4,[(.read,b.stream+48,8)]⟩,
   ⟨b.entry+68,4,[]⟩,
   ⟨b.entry+72,4,[]⟩]

theorem ordinaryScope (e : Loaded l a) : Scoped os.profile a.b (ordinaryLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 64)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads os.profile a.b (a.b.stream+48) 8 from .inl (g.streamRead (d := 48) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 68)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 72)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem ordinaryGate (e : Loaded l a) (c : Children Arm64.State)
    (h : OnEntry (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue) .ordinary) :
    ∃ s t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (initLog os.profile a.b).map Observation.step) a.initial s ∧
      Path engine os.profile a.b (prepareLog os.profile a.b ++ ordinaryLog a.b) s t ∧
      Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (staged a) ∧
      Active a t 228 := by
  obtain ⟨s,u0,beg,prep,bank,f0,sp,p0,arena,actions,freed,conn,stream,live,vec,plat⟩ := prepare e c
  have g := e.geometry
  let fl := flags (readState a.b (bytes a.initial.mem) a.queue)
  have pending : fl &&& 2 = 0 := h
  have addr0 : reg u0 20 = a.b.stream := stream
  have rd0 := g.streamRead (n := 8) (d := 48) (by decide) (by decide)
  have val0 : u0.mem.read64 (reg u0 20+48) = fl := by
    have fit : (a.b.stream+48).toNat+8 ≤ 2^64 := subvalid g.state rd0
    rw [addr0,read_word _ _ fit]
    exact bank.flagsWord g a.queue
  have r0 := at_inst64 (s := u0) e f0 live p0
    (f0.read e _ _ (by rw [addr0];exact .inl rd0))
  let u1 := inst64 u0
  change Path engine os.profile a.b [⟨a.b.entry+64,4,[(.read,reg u0 20+48,8)]⟩] u0 u1 at r0
  rw [addr0] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry+68 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst68 (s := u1) e f1 live p1
  let u2 := inst68 u1
  change Path engine os.profile a.b [⟨a.b.entry+68,4,[]⟩] u1 u2 at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.pc = a.b.entry+72 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst72 (s := u2) e f2 live p2
  have test2 : ConditionHolds .EQ u2.pstate = true := by
    have same : reg u1 9 = fl := val0
    change (reg u1 9 &&& 2 == 0) = true
    rw [same]
    exact beq_iff_eq.mpr pending
  rw [inst72,test2,if_pos rfl] at r2
  let u3 := {u2 with pc := u2.pc+156}
  change Path engine os.profile a.b [⟨a.b.entry+72,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+228 := by
    change u2.pc+156 = _
    rw [p2,BitVec.add_assoc];rfl
  have gate : Path engine os.profile a.b (ordinaryLog a.b) u0 u3 :=
    r0.append (r1.append r2)
  exact ⟨s,u3,beg,prep.append gate,bank,f2,p3,sp,arena,actions,stream,conn,
    freed,live,vec,plat⟩

def assignedLog (b : Buffers) : List Event :=
  [⟨b.entry+64,4,[(.read,b.stream+48,8)]⟩,
   ⟨b.entry+68,4,[]⟩,
   ⟨b.entry+72,4,[]⟩,
   ⟨b.entry+76,4,[(.read,b.stream+32,8)]⟩,
   ⟨b.entry+80,4,[]⟩,
   ⟨b.entry+84,4,[]⟩]

theorem assignedScope (e : Loaded l a) : Scoped os.profile a.b (assignedLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 64)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads os.profile a.b (a.b.stream+48) 8 from .inl (g.streamRead (d := 48) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 68)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 72)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 76)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+32,8)) (show reads os.profile a.b (a.b.stream+32) 8 from .inl (g.streamRead (d := 32) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 80)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 84)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem assignedGate (e : Loaded l a) (c : Children Arm64.State)
    (h : OnEntry (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue) .assigned) :
    ∃ s t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (initLog os.profile a.b).map Observation.step) a.initial s ∧
      Path engine os.profile a.b (prepareLog os.profile a.b ++ assignedLog a.b) s t ∧
      Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (staged a) ∧
      Active a t 100 := by
  obtain ⟨s,u0,beg,prep,bank,f0,sp,p0,arena,actions,freed,conn,stream,live,vec,plat⟩ := prepare e c
  have g := e.geometry
  let fl := flags (readState a.b (bytes a.initial.mem) a.queue)
  have pending : fl &&& 2 ≠ 0 := h.1
  let sid := (readRequest a.b (bytes a.initial.mem)).id
  have known : sid ≠ -1 := h.2
  have addr0 : reg u0 20 = a.b.stream := stream
  have rd0 := g.streamRead (n := 8) (d := 48) (by decide) (by decide)
  have val0 : u0.mem.read64 (reg u0 20+48) = fl := by
    have fit : (a.b.stream+48).toNat+8 ≤ 2^64 := subvalid g.state rd0
    rw [addr0,read_word _ _ fit]
    exact bank.flagsWord g a.queue
  have r0 := at_inst64 (s := u0) e f0 live p0
    (f0.read e _ _ (by rw [addr0];exact .inl rd0))
  let u1 := inst64 u0
  change Path engine os.profile a.b [⟨a.b.entry+64,4,[(.read,reg u0 20+48,8)]⟩] u0 u1 at r0
  rw [addr0] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry+68 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst68 (s := u1) e f1 live p1
  let u2 := inst68 u1
  change Path engine os.profile a.b [⟨a.b.entry+68,4,[]⟩] u1 u2 at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.pc = a.b.entry+72 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst72 (s := u2) e f2 live p2
  have test2 : ConditionHolds .EQ u2.pstate = false := by
    have same : reg u1 9 = fl := val0
    change (reg u1 9 &&& 2 == 0) = false
    rw [same]
    simp only [beq_eq_false_iff_ne.mpr pending];try rfl
  rw [inst72,test2,if_neg (by decide)] at r2
  let u3 := {u2 with pc := u2.pc+4}
  change Path engine os.profile a.b [⟨a.b.entry+72,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry+76 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have live3 : u3.status = .Running := live
  have sp3 : u3.sp = a.b.fp os.profile := sp
  have stream3 : reg u3 20 = a.b.stream := stream
  have bank3 : Installed os.profile a.b (bytes a.initial.mem) (bytes u3.mem) (staged a) := bank
  have saved3 : reg u3 26 = a.b.freed := freed
  have plat3 : reg u3 18 = reg a.initial 18 := plat
  have vec3 : u3.vregs = a.initial.vregs := vec
  have arena : reg u3 27 = a.b.arena := arena
  have actions : reg u3 28 = a.b.actions := actions
  have conn : reg u3 19 = a.b.connection := conn
  clear_value u3
  have bank := bank3
  have live := live3
  have sp := sp3
  have stream := stream3
  have freed := saved3
  have plat := plat3
  have vec := vec3
  have addr3 : reg u3 20 = a.b.stream := stream
  have rd3 := g.streamRead (n := 8) (d := 32) (by decide) (by decide)
  have val3 : u3.mem.read64 (reg u3 20+32) = sid := by
    have fit : (a.b.stream+32).toNat+8 ≤ 2^64 := subvalid g.state rd3
    rw [addr3,read_word _ _ fit]
    exact bank.idWord g
  have r3 := at_inst76 (s := u3) e f3 live p3
    (f3.read e _ _ (by rw [addr3];exact .inl rd3))
  let u4 := inst76 u3
  change Path engine os.profile a.b [⟨a.b.entry+76,4,[(.read,reg u3 20+32,8)]⟩] u3 u4 at r3
  rw [addr3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry+80 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst80 (s := u4) e f4 live p4
  let u5 := inst80 u4
  change Path engine os.profile a.b [⟨a.b.entry+80,4,[]⟩] u4 u5 at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry+84 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have r5 := at_inst84 (s := u5) e f5 live p5
  have test5 : ConditionHolds .NE u5.pstate = true := by
    have same : reg u4 9 = sid := val3
    change (! ConditionHolds .EQ (AddWithCarry64 (reg u4 9) 1 false).2) = true
    rw [same,sameID,decide_eq_false known]
    rfl
  rw [inst84,test5,if_pos rfl] at r5
  let u6 := {u5 with pc := u5.pc+16}
  change Path engine os.profile a.b [⟨a.b.entry+84,4,[]⟩] u5 u6 at r5
  have p6 : u6.pc = a.b.entry+100 := by
    change u5.pc+16 = _
    rw [p5,BitVec.add_assoc];rfl
  have gate : Path engine os.profile a.b (assignedLog a.b) u0 u6 :=
    r0.append (r1.append (r2.append (r3.append (r4.append r5))))
  exact ⟨s,u6,beg,prep.append gate,bank,f5,p6,sp,arena,actions,stream,conn,
    freed,live,vec,plat⟩

def peerLog (b : Buffers) : List Event :=
  [⟨b.entry+64,4,[(.read,b.stream+48,8)]⟩,
   ⟨b.entry+68,4,[]⟩,
   ⟨b.entry+72,4,[]⟩,
   ⟨b.entry+76,4,[(.read,b.stream+32,8)]⟩,
   ⟨b.entry+80,4,[]⟩,
   ⟨b.entry+84,4,[]⟩,
   ⟨b.entry+88,4,[(.read,b.stream+48,8)]⟩,
   ⟨b.entry+92,4,[]⟩,
   ⟨b.entry+96,4,[]⟩]

theorem peerScope (e : Loaded l a) : Scoped os.profile a.b (peerLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 64)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads os.profile a.b (a.b.stream+48) 8 from .inl (g.streamRead (d := 48) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 68)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 72)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 76)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+32,8)) (show reads os.profile a.b (a.b.stream+32) 8 from .inl (g.streamRead (d := 32) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 80)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 84)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 88)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads os.profile a.b (a.b.stream+48) 8 from .inl (g.streamRead (d := 48) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 92)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 96)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem peerGate (e : Loaded l a) (c : Children Arm64.State)
    (h : OnEntry (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue) .peer) :
    ∃ s t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (initLog os.profile a.b).map Observation.step) a.initial s ∧
      Path engine os.profile a.b (prepareLog os.profile a.b ++ peerLog a.b) s t ∧
      Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (staged a) ∧
      Active a t 100 := by
  obtain ⟨s,u0,beg,prep,bank,f0,sp,p0,arena,actions,freed,conn,stream,live,vec,plat⟩ := prepare e c
  have g := e.geometry
  let fl := flags (readState a.b (bytes a.initial.mem) a.queue)
  have pending : fl &&& 2 ≠ 0 := h.1
  have localBit : fl &&& 1 ≠ 0 := h.2.2
  have addr0 : reg u0 20 = a.b.stream := stream
  have rd0 := g.streamRead (n := 8) (d := 48) (by decide) (by decide)
  have val0 : u0.mem.read64 (reg u0 20+48) = fl := by
    have fit : (a.b.stream+48).toNat+8 ≤ 2^64 := subvalid g.state rd0
    rw [addr0,read_word _ _ fit]
    exact bank.flagsWord g a.queue
  have r0 := at_inst64 (s := u0) e f0 live p0
    (f0.read e _ _ (by rw [addr0];exact .inl rd0))
  let u1 := inst64 u0
  change Path engine os.profile a.b [⟨a.b.entry+64,4,[(.read,reg u0 20+48,8)]⟩] u0 u1 at r0
  rw [addr0] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry+68 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst68 (s := u1) e f1 live p1
  let u2 := inst68 u1
  change Path engine os.profile a.b [⟨a.b.entry+68,4,[]⟩] u1 u2 at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.pc = a.b.entry+72 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst72 (s := u2) e f2 live p2
  have test2 : ConditionHolds .EQ u2.pstate = false := by
    have same : reg u1 9 = fl := val0
    change (reg u1 9 &&& 2 == 0) = false
    rw [same]
    simp only [beq_eq_false_iff_ne.mpr pending];try rfl
  rw [inst72,test2,if_neg (by decide)] at r2
  let u3 := {u2 with pc := u2.pc+4}
  change Path engine os.profile a.b [⟨a.b.entry+72,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry+76 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have live3 : u3.status = .Running := live
  have sp3 : u3.sp = a.b.fp os.profile := sp
  have stream3 : reg u3 20 = a.b.stream := stream
  have bank3 : Installed os.profile a.b (bytes a.initial.mem) (bytes u3.mem) (staged a) := bank
  have saved3 : reg u3 26 = a.b.freed := freed
  have plat3 : reg u3 18 = reg a.initial 18 := plat
  have vec3 : u3.vregs = a.initial.vregs := vec
  have arena : reg u3 27 = a.b.arena := arena
  have actions : reg u3 28 = a.b.actions := actions
  have conn : reg u3 19 = a.b.connection := conn
  clear_value u3
  have bank := bank3
  have live := live3
  have sp := sp3
  have stream := stream3
  have freed := saved3
  have plat := plat3
  have vec := vec3
  have addr3 : reg u3 20 = a.b.stream := stream
  have rd3 := g.streamRead (n := 8) (d := 32) (by decide) (by decide)
  have val3 : u3.mem.read64 (reg u3 20+32) = -1 := by
    have fit : (a.b.stream+32).toNat+8 ≤ 2^64 := subvalid g.state rd3
    rw [addr3,read_word _ _ fit]
    exact (bank.idWord g).trans h.2.1
  have r3 := at_inst76 (s := u3) e f3 live p3
    (f3.read e _ _ (by rw [addr3];exact .inl rd3))
  let u4 := inst76 u3
  change Path engine os.profile a.b [⟨a.b.entry+76,4,[(.read,reg u3 20+32,8)]⟩] u3 u4 at r3
  rw [addr3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry+80 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst80 (s := u4) e f4 live p4
  let u5 := inst80 u4
  change Path engine os.profile a.b [⟨a.b.entry+80,4,[]⟩] u4 u5 at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry+84 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have r5 := at_inst84 (s := u5) e f5 live p5
  have test5 : ConditionHolds .NE u5.pstate = false := by
    have same : reg u4 9 = -1 := val3
    change ConditionHolds .NE (AddWithCarry64 (reg u4 9) 1 false).2 = false
    rw [same]
    rfl
  rw [inst84,test5,if_neg (by decide)] at r5
  let u6 := {u5 with pc := u5.pc+4}
  change Path engine os.profile a.b [⟨a.b.entry+84,4,[]⟩] u5 u6 at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.pc = a.b.entry+88 := by
    change u5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  have live6 : u6.status = .Running := live
  have sp6 : u6.sp = a.b.fp os.profile := sp
  have stream6 : reg u6 20 = a.b.stream := stream
  have bank6 : Installed os.profile a.b (bytes a.initial.mem) (bytes u6.mem) (staged a) := bank
  have saved6 : reg u6 26 = a.b.freed := freed
  have plat6 : reg u6 18 = reg a.initial 18 := plat
  have vec6 : u6.vregs = a.initial.vregs := vec
  have arena : reg u6 27 = a.b.arena := arena
  have actions : reg u6 28 = a.b.actions := actions
  have conn : reg u6 19 = a.b.connection := conn
  clear_value u6
  have bank := bank6
  have live := live6
  have sp := sp6
  have stream := stream6
  have freed := saved6
  have plat := plat6
  have vec := vec6
  have addr6 : reg u6 20 = a.b.stream := stream
  have rd6 := g.streamRead (n := 8) (d := 48) (by decide) (by decide)
  have val6 : u6.mem.read64 (reg u6 20+48) = fl := by
    have fit : (a.b.stream+48).toNat+8 ≤ 2^64 := subvalid g.state rd6
    rw [addr6,read_word _ _ fit]
    exact bank.flagsWord g a.queue
  have r6 := at_inst88 (s := u6) e f6 live p6
    (f6.read e _ _ (by rw [addr6];exact .inl rd6))
  let u7 := inst88 u6
  change Path engine os.profile a.b [⟨a.b.entry+88,4,[(.read,reg u6 20+48,8)]⟩] u6 u7 at r6
  rw [addr6] at r6
  have f7 : Framed a u7 := f6
  have p7 : u7.pc = a.b.entry+92 := by
    change u6.pc+4 = _
    rw [p6,BitVec.add_assoc];rfl
  have r7 := at_inst92 (s := u7) e f7 live p7
  let u8 := inst92 u7
  change Path engine os.profile a.b [⟨a.b.entry+92,4,[]⟩] u7 u8 at r7
  have f8 : Framed a u8 := f7
  have p8 : u8.pc = a.b.entry+96 := by
    change u7.pc+4 = _
    rw [p7,BitVec.add_assoc];rfl
  have r8 := at_inst96 (s := u8) e f8 live p8
  have test8 : ConditionHolds .EQ u8.pstate = false := by
    have same : reg u7 9 = fl := val6
    change (reg u7 9 &&& 1 == 0) = false
    rw [same]
    exact beq_eq_false_iff_ne.mpr localBit
  rw [inst96,test8,if_neg (by decide)] at r8
  let u9 := {u8 with pc := u8.pc+4}
  change Path engine os.profile a.b [⟨a.b.entry+96,4,[]⟩] u8 u9 at r8
  have p9 : u9.pc = a.b.entry+100 := by
    change u8.pc+4 = _
    rw [p8,BitVec.add_assoc];rfl
  have gate : Path engine os.profile a.b (peerLog a.b) u0 u9 :=
    r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append r8)))))))
  exact ⟨s,u9,beg,prep.append gate,bank,f8,p9,sp,arena,actions,stream,conn,
    freed,live,vec,plat⟩

end Quic.StreamTell.ARM64
