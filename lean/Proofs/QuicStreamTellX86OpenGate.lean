import Proofs.QuicStreamTellOpenMode
import Proofs.QuicStreamTellX86QueryRoom
import Proofs.QuicStreamTellX86Deferred

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

private theorem sameID (x y : Val) (f : Flags) :
    Cc.e.eval (Flags.sub .q x y f) = decide (x = y) := by
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,Value.trunc,Size.mask,mask]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq]
  bv_omega

def ordinaryLog (b : Buffers) : List Event :=
  [⟨b.entry+46,4,[(.read,b.stream+48,1)]⟩,
   ⟨b.entry+50,6,[]⟩]

theorem ordinaryScope (e : Loaded l a) : Scoped os.profile a.b (ordinaryLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 46)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+48,1)) (show reads os.profile a.b (a.b.stream+48) 1 from .inl (g.streamRead (d := 48) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 50)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem ordinaryGate (e : Loaded l a) (c : Children Cpu)
    (h : OnEntry (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue) .ordinary) :
    ∃ s t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (initLog os.profile a.b).map Observation.step) a.initial s ∧
      Path engine os.profile a.b (prepareLog os.profile a.b ++ ordinaryLog a.b) s t ∧
      Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (staged a) ∧
      Active a t 210 := by
  obtain ⟨s,u0,beg,prep,bank,f0,sp,p0,arena,actions,conn,stream,live,df,amb⟩ := prepare e c
  have g := e.geometry
  let fl := flags (readState a.b (bytes a.initial.mem) a.queue)
  have pending : fl &&& 2 = 0 := h
  have addr0 : u0.regs.rbp = a.b.stream := stream
  have rd0 := g.streamRead (n := 8) (d := 48) (by decide) (by decide)
  have val0 : u0.mem.readSize .q (u0.regs.rbp+48) = fl := by
    have fit : (a.b.stream+48).toNat+8 ≤ 2^64 := subvalid g.state rd0
    rw [addr0,read_word _ _ fit]
    exact bank.flagsWord g a.queue
  have r0 := at_inst46 (s := u0) e f0 live p0
  let u1 := inst46 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,u0.regs.rbp+48,1)]⟩] u0 u1 at r0
  rw [p0,addr0] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.rip = a.b.entry+50 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst50 (s := u1) e f1 live p1
  have test1 : Cc.e.eval u1.flags = true := by
    have hbit := byteTest u0.mem (u0.regs.rbp+48) u0.undefBit.1 u0.flags 1 (by decide)
    rw [val0] at hbit
    change Cc.e.eval _ = (fl &&& 2 == 0) at hbit
    exact hbit.trans (beq_iff_eq.mpr pending)
  rw [inst50,test1,if_pos rfl] at r1
  have canon : canonical (a.b.entry+210) = true :=
    (e.executable _ (g.site (d := 210) (by rw [size os];decide))).2
  have target : u1.rip+6+154 = a.b.entry+210 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  erw [target,Cpu.setRipChecked,if_pos canon] at r1
  let u2 := {u1 with rip := a.b.entry+210}
  change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+210 := rfl
  have gate : Path engine os.profile a.b (ordinaryLog a.b) u0 u2 :=
    r0.append r1
  exact ⟨s,u2,beg,prep.append gate,bank,f1,p2,sp,arena,actions,stream,conn,
    live,df,amb⟩

def assignedLog (b : Buffers) : List Event :=
  [⟨b.entry+46,4,[(.read,b.stream+48,1)]⟩,
   ⟨b.entry+50,6,[]⟩,
   ⟨b.entry+56,5,[(.read,b.stream+32,8)]⟩,
   ⟨b.entry+61,2,[]⟩]

theorem assignedScope (e : Loaded l a) : Scoped os.profile a.b (assignedLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 46)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+48,1)) (show reads os.profile a.b (a.b.stream+48) 1 from .inl (g.streamRead (d := 48) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 50)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 56)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+32,8)) (show reads os.profile a.b (a.b.stream+32) 8 from .inl (g.streamRead (d := 32) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 61)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem assignedGate (e : Loaded l a) (c : Children Cpu)
    (h : OnEntry (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue) .assigned) :
    ∃ s t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (initLog os.profile a.b).map Observation.step) a.initial s ∧
      Path engine os.profile a.b (prepareLog os.profile a.b ++ assignedLog a.b) s t ∧
      Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (staged a) ∧
      Active a t 73 := by
  obtain ⟨s,u0,beg,prep,bank,f0,sp,p0,arena,actions,conn,stream,live,df,amb⟩ := prepare e c
  have g := e.geometry
  let fl := flags (readState a.b (bytes a.initial.mem) a.queue)
  have pending : fl &&& 2 ≠ 0 := h.1
  let sid := (readRequest a.b (bytes a.initial.mem)).id
  have known : sid ≠ -1 := h.2
  have addr0 : u0.regs.rbp = a.b.stream := stream
  have rd0 := g.streamRead (n := 8) (d := 48) (by decide) (by decide)
  have val0 : u0.mem.readSize .q (u0.regs.rbp+48) = fl := by
    have fit : (a.b.stream+48).toNat+8 ≤ 2^64 := subvalid g.state rd0
    rw [addr0,read_word _ _ fit]
    exact bank.flagsWord g a.queue
  have r0 := at_inst46 (s := u0) e f0 live p0
  let u1 := inst46 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,u0.regs.rbp+48,1)]⟩] u0 u1 at r0
  rw [p0,addr0] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.rip = a.b.entry+50 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst50 (s := u1) e f1 live p1
  have test1 : Cc.e.eval u1.flags = false := by
    have hbit := byteTest u0.mem (u0.regs.rbp+48) u0.undefBit.1 u0.flags 1 (by decide)
    rw [val0] at hbit
    change Cc.e.eval _ = (fl &&& 2 == 0) at hbit
    exact hbit.trans (beq_eq_false_iff_ne.mpr pending)
  rw [inst50,test1,if_neg (by decide)] at r1
  let u2 := {u1 with rip := u1.rip+6}
  change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.rip = a.b.entry+56 := by
    change u1.rip+6 = _
    rw [p1,BitVec.add_assoc];rfl
  have live2 : u2.ms = none := live
  have sp2 : u2.regs.rsp = a.b.fp os.profile := sp
  have stream2 : u2.regs.rbp = a.b.stream := stream
  have bank2 : Installed os.profile a.b (bytes a.initial.mem) (bytes u2.mem) (staged a) := bank
  have amb2 : Quic.HeapFree.X86_64.ambient u2 = Quic.HeapFree.X86_64.ambient a.initial := amb
  have arena : u2.regs.r15 = a.b.arena := arena
  have actions : u2.regs.r14 = a.b.actions := actions
  have conn : u2.regs.rbx = a.b.connection := conn
  have df : u2.flags.df = false := df
  clear_value u2
  have bank := bank2
  have live := live2
  have sp := sp2
  have stream := stream2
  have amb := amb2
  have addr2 : u2.regs.rbp = a.b.stream := stream
  have rd2 := g.streamRead (n := 8) (d := 32) (by decide) (by decide)
  have val2 : u2.mem.readSize .q (u2.regs.rbp+32) = sid := by
    have fit : (a.b.stream+32).toNat+8 ≤ 2^64 := subvalid g.state rd2
    rw [addr2,read_word _ _ fit]
    exact bank.idWord g
  have r2 := at_inst56 (s := u2) e f2 live p2
  let u3 := inst56 u2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,5,[(.read,u2.regs.rbp+32,8)]⟩] u2 u3 at r2
  rw [p2,addr2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry+61 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst61 (s := u3) e f3 live p3
  have test3 : Cc.ne.eval u3.flags = true := by
    have same := sameID (u2.mem.readSize .q (u2.regs.rbp+32)) (-1) u2.flags
    have neq : u2.mem.readSize .q (u2.regs.rbp+32) ≠ -1 := by rw [val2];exact known
    rw [decide_eq_false neq] at same
    change (! Cc.e.eval u3.flags) = true
    rw [show Cc.e.eval u3.flags = false from same]
    rfl
  rw [inst61,test3,if_pos rfl] at r3
  have canon : canonical (a.b.entry+73) = true :=
    (e.executable _ (g.site (d := 73) (by rw [size os];decide))).2
  have target : u3.rip+2+10 = a.b.entry+73 := by
    rw [p3];simp only [BitVec.add_assoc];rfl
  erw [target,Cpu.setRipChecked,if_pos canon] at r3
  let u4 := {u3 with rip := a.b.entry+73}
  change Path engine os.profile a.b [⟨u3.rip,2,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+73 := rfl
  have gate : Path engine os.profile a.b (assignedLog a.b) u0 u4 :=
    r0.append (r1.append (r2.append r3))
  exact ⟨s,u4,beg,prep.append gate,bank,f3,p4,sp,arena,actions,stream,conn,
    live,df,amb⟩

def peerLog (b : Buffers) : List Event :=
  [⟨b.entry+46,4,[(.read,b.stream+48,1)]⟩,
   ⟨b.entry+50,6,[]⟩,
   ⟨b.entry+56,5,[(.read,b.stream+32,8)]⟩,
   ⟨b.entry+61,2,[]⟩,
   ⟨b.entry+63,4,[(.read,b.stream+48,1)]⟩,
   ⟨b.entry+67,6,[]⟩]

theorem peerScope (e : Loaded l a) : Scoped os.profile a.b (peerLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 46)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+48,1)) (show reads os.profile a.b (a.b.stream+48) 1 from .inl (g.streamRead (d := 48) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 50)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 56)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+32,8)) (show reads os.profile a.b (a.b.stream+32) 8 from .inl (g.streamRead (d := 32) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 61)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 63)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+48,1)) (show reads os.profile a.b (a.b.stream+48) 1 from .inl (g.streamRead (d := 48) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 67)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem peerGate (e : Loaded l a) (c : Children Cpu)
    (h : OnEntry (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue) .peer) :
    ∃ s t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (initLog os.profile a.b).map Observation.step) a.initial s ∧
      Path engine os.profile a.b (prepareLog os.profile a.b ++ peerLog a.b) s t ∧
      Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (staged a) ∧
      Active a t 73 := by
  obtain ⟨s,u0,beg,prep,bank,f0,sp,p0,arena,actions,conn,stream,live,df,amb⟩ := prepare e c
  have g := e.geometry
  let fl := flags (readState a.b (bytes a.initial.mem) a.queue)
  have pending : fl &&& 2 ≠ 0 := h.1
  have localBit : fl &&& 1 ≠ 0 := h.2.2
  have addr0 : u0.regs.rbp = a.b.stream := stream
  have rd0 := g.streamRead (n := 8) (d := 48) (by decide) (by decide)
  have val0 : u0.mem.readSize .q (u0.regs.rbp+48) = fl := by
    have fit : (a.b.stream+48).toNat+8 ≤ 2^64 := subvalid g.state rd0
    rw [addr0,read_word _ _ fit]
    exact bank.flagsWord g a.queue
  have r0 := at_inst46 (s := u0) e f0 live p0
  let u1 := inst46 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,u0.regs.rbp+48,1)]⟩] u0 u1 at r0
  rw [p0,addr0] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.rip = a.b.entry+50 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst50 (s := u1) e f1 live p1
  have test1 : Cc.e.eval u1.flags = false := by
    have hbit := byteTest u0.mem (u0.regs.rbp+48) u0.undefBit.1 u0.flags 1 (by decide)
    rw [val0] at hbit
    change Cc.e.eval _ = (fl &&& 2 == 0) at hbit
    exact hbit.trans (beq_eq_false_iff_ne.mpr pending)
  rw [inst50,test1,if_neg (by decide)] at r1
  let u2 := {u1 with rip := u1.rip+6}
  change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.rip = a.b.entry+56 := by
    change u1.rip+6 = _
    rw [p1,BitVec.add_assoc];rfl
  have live2 : u2.ms = none := live
  have sp2 : u2.regs.rsp = a.b.fp os.profile := sp
  have stream2 : u2.regs.rbp = a.b.stream := stream
  have bank2 : Installed os.profile a.b (bytes a.initial.mem) (bytes u2.mem) (staged a) := bank
  have amb2 : Quic.HeapFree.X86_64.ambient u2 = Quic.HeapFree.X86_64.ambient a.initial := amb
  have arena : u2.regs.r15 = a.b.arena := arena
  have actions : u2.regs.r14 = a.b.actions := actions
  have conn : u2.regs.rbx = a.b.connection := conn
  have df : u2.flags.df = false := df
  clear_value u2
  have bank := bank2
  have live := live2
  have sp := sp2
  have stream := stream2
  have amb := amb2
  have addr2 : u2.regs.rbp = a.b.stream := stream
  have rd2 := g.streamRead (n := 8) (d := 32) (by decide) (by decide)
  have val2 : u2.mem.readSize .q (u2.regs.rbp+32) = -1 := by
    have fit : (a.b.stream+32).toNat+8 ≤ 2^64 := subvalid g.state rd2
    rw [addr2,read_word _ _ fit]
    exact (bank.idWord g).trans h.2.1
  have r2 := at_inst56 (s := u2) e f2 live p2
  let u3 := inst56 u2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,5,[(.read,u2.regs.rbp+32,8)]⟩] u2 u3 at r2
  rw [p2,addr2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry+61 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst61 (s := u3) e f3 live p3
  have test3 : Cc.ne.eval u3.flags = false := by
    change (! (Flags.sub .q (u2.mem.readSize .q (u2.regs.rbp+32)) (-1) u2.flags).zf) = false
    rw [val2]
    rfl
  rw [inst61,test3,if_neg (by decide)] at r3
  let u4 := {u3 with rip := u3.rip+2}
  change Path engine os.profile a.b [⟨u3.rip,2,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry+63 := by
    change u3.rip+2 = _
    rw [p3,BitVec.add_assoc];rfl
  have live4 : u4.ms = none := live
  have sp4 : u4.regs.rsp = a.b.fp os.profile := sp
  have stream4 : u4.regs.rbp = a.b.stream := stream
  have bank4 : Installed os.profile a.b (bytes a.initial.mem) (bytes u4.mem) (staged a) := bank
  have amb4 : Quic.HeapFree.X86_64.ambient u4 = Quic.HeapFree.X86_64.ambient a.initial := amb
  have arena : u4.regs.r15 = a.b.arena := arena
  have actions : u4.regs.r14 = a.b.actions := actions
  have conn : u4.regs.rbx = a.b.connection := conn
  have df : u4.flags.df = false := df
  clear_value u4
  have bank := bank4
  have live := live4
  have sp := sp4
  have stream := stream4
  have amb := amb4
  have addr4 : u4.regs.rbp = a.b.stream := stream
  have rd4 := g.streamRead (n := 8) (d := 48) (by decide) (by decide)
  have val4 : u4.mem.readSize .q (u4.regs.rbp+48) = fl := by
    have fit : (a.b.stream+48).toNat+8 ≤ 2^64 := subvalid g.state rd4
    rw [addr4,read_word _ _ fit]
    exact bank.flagsWord g a.queue
  have r4 := at_inst63 (s := u4) e f4 live p4
  let u5 := inst63 u4
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r4
  change Path engine os.profile a.b [⟨u4.rip,4,[(.read,u4.regs.rbp+48,1)]⟩] u4 u5 at r4
  rw [p4,addr4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry+67 := by
    change u4.rip+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have r5 := at_inst67 (s := u5) e f5 live p5
  have test5 : Cc.e.eval u5.flags = false := by
    have hbit := byteTest u4.mem (u4.regs.rbp+48) u4.undefBit.1 u4.flags 0 (by decide)
    rw [val4] at hbit
    change Cc.e.eval _ = (fl &&& 1 == 0) at hbit
    exact hbit.trans (beq_eq_false_iff_ne.mpr localBit)
  rw [inst67,test5,if_neg (by decide)] at r5
  let u6 := {u5 with rip := u5.rip+6}
  change Path engine os.profile a.b [⟨u5.rip,6,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have p6 : u6.rip = a.b.entry+73 := by
    change u5.rip+6 = _
    rw [p5,BitVec.add_assoc];rfl
  have gate : Path engine os.profile a.b (peerLog a.b) u0 u6 :=
    r0.append (r1.append (r2.append (r3.append (r4.append r5))))
  exact ⟨s,u6,beg,prep.append gate,bank,f5,p6,sp,arena,actions,stream,conn,
    live,df,amb⟩

end Quic.StreamTell.X86_64
