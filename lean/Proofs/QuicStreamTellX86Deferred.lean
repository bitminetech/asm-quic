import Proofs.QuicStreamTellGate
import Proofs.QuicStreamTellX86GateSites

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

def deferredLog (b : Buffers) : List Event :=
  [⟨b.entry+46,4,[(.read,b.stream+48,1)]⟩,
   ⟨b.entry+50,6,[]⟩,
   ⟨b.entry+56,5,[(.read,b.stream+32,8)]⟩,
   ⟨b.entry+61,2,[]⟩,
   ⟨b.entry+63,4,[(.read,b.stream+48,1)]⟩,
   ⟨b.entry+67,6,[]⟩,
   ⟨b.entry+210,4,[(.read,b.stream+48,1)]⟩,
   ⟨b.entry+214,6,[]⟩,
   ⟨b.entry+1125,2,[]⟩]

theorem deferredScope (e : Loaded l a) : Scoped os.profile a.b (deferredLog a.b) := by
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
  refine Scoped.cons (g.observed (d := 210)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+48,1)) (show reads os.profile a.b (a.b.stream+48) 1 from .inl (g.streamRead (d := 48) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 214)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1125)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem byteTest (m : Mem) (a : Address) (u : Bool) (f : Flags) (i : Nat) (small : i < 8) :
    Cc.e.eval (Flags.logic .b (m.readSize .b a &&& BitVec.twoPow 64 i) u f) =
      (m.readSize .q a &&& BitVec.twoPow 64 i == 0) := by
  have same : (m.readSize .b a &&& BitVec.twoPow 64 i) &&& 255 =
      m.readSize .q a &&& BitVec.twoPow 64 i := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    by_cases hit : i = j
    · subst j
      have lo : m.readSize .b a = (m.read a).setWidth 64 := by
        simp [Mem.readSize,Mem.readN,Size.bytes]
      have bit : (255 : Address).getLsbD i = true := by
        change (BitVec.allOnes 8 |>.setWidth 64).getLsbD i = true
        simp only [BitVec.getLsbD_setWidth,BitVec.getLsbD_allOnes,small,show i < 64 by omega,decide_true,Bool.and_true]
      rw [lo]
      change _ = (m.readN a 8 &&& BitVec.twoPow 64 i).getLsbD i
      rw [Mem.readN]
      simp only [BitVec.getLsbD_and,bit,Bool.and_true,BitVec.getLsbD_setWidth,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,small,show i < 64 by omega,decide_true,Bool.not_true,Bool.true_and,Bool.false_and,Bool.false_or]
    · simp [BitVec.getLsbD_and,BitVec.getLsbD_twoPow,hit]
  change ((_ &&& _) &&& 255 == 0) = _
  rw [same]

theorem deferGate (e : Loaded l a) (c : Children Cpu)
    (h : Deferred a.b (bytes a.initial.mem) a.queue) :
    ∃ s t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (initLog os.profile a.b).map Observation.step) a.initial s ∧
      Path engine os.profile a.b (prepareLog os.profile a.b ++ deferredLog a.b) s t ∧
      Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (staged a) ∧
      AtReturn a t 0 := by
  obtain ⟨s,u0,beg,prep,bank,f0,sp,p0,arena,actions,conn,stream,live,df,amb⟩ := prepare e c
  have g := e.geometry
  let fl := flags (readState a.b (bytes a.initial.mem) a.queue)
  have pending : fl &&& 2 ≠ 0 := h.pending
  have localBit : fl &&& 1 = 0 := h.localStream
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
    exact (bank.idWord g).trans h.unassigned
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
  have test5 : Cc.e.eval u5.flags = true := by
    have hbit := byteTest u4.mem (u4.regs.rbp+48) u4.undefBit.1 u4.flags 0 (by decide)
    rw [val4] at hbit
    change Cc.e.eval _ = (fl &&& 1 == 0) at hbit
    exact hbit.trans (beq_iff_eq.mpr localBit)
  rw [inst67,test5,if_pos rfl] at r5
  have canon5 : canonical (a.b.entry+210) = true :=
    (e.executable _ (g.site (d := 210) (by rw [size os];decide))).2
  have target5 : u5.rip+6+137 = a.b.entry+210 := by
    rw [p5];simp only [BitVec.add_assoc];rfl
  erw [target5,Cpu.setRipChecked,if_pos canon5] at r5
  let u6 := {u5 with rip := a.b.entry+210}
  change Path engine os.profile a.b [⟨u5.rip,6,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.rip = a.b.entry+210 := rfl
  have live6 : u6.ms = none := live
  have sp6 : u6.regs.rsp = a.b.fp os.profile := sp
  have stream6 : u6.regs.rbp = a.b.stream := stream
  have bank6 : Installed os.profile a.b (bytes a.initial.mem) (bytes u6.mem) (staged a) := bank
  have amb6 : Quic.HeapFree.X86_64.ambient u6 = Quic.HeapFree.X86_64.ambient a.initial := amb
  clear_value u6
  have bank := bank6
  have live := live6
  have sp := sp6
  have stream := stream6
  have amb := amb6
  have addr6 : u6.regs.rbp = a.b.stream := stream
  have rd6 := g.streamRead (n := 8) (d := 48) (by decide) (by decide)
  have val6 : u6.mem.readSize .q (u6.regs.rbp+48) = fl := by
    have fit : (a.b.stream+48).toNat+8 ≤ 2^64 := subvalid g.state rd6
    rw [addr6,read_word _ _ fit]
    exact bank.flagsWord g a.queue
  have r6 := at_inst210 (s := u6) e f6 live p6
  let u7 := inst210 u6
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r6
  change Path engine os.profile a.b [⟨u6.rip,4,[(.read,u6.regs.rbp+48,1)]⟩] u6 u7 at r6
  rw [p6,addr6] at r6
  have f7 : Framed a u7 := f6
  have p7 : u7.rip = a.b.entry+214 := by
    change u6.rip+4 = _
    rw [p6,BitVec.add_assoc];rfl
  have r7 := at_inst214 (s := u7) e f7 live p7
  have test7 : Cc.ne.eval u7.flags = true := by
    have hbit := byteTest u6.mem (u6.regs.rbp+48) u6.undefBit.1 u6.flags 1 (by decide)
    rw [val6] at hbit
    change Cc.e.eval _ = (fl &&& 2 == 0) at hbit
    change (! Cc.e.eval u7.flags) = true
    rw [show Cc.e.eval u7.flags = (fl &&& 2 == 0) from hbit]
    simp only [beq_eq_false_iff_ne.mpr pending];try rfl
  rw [inst214,test7,if_pos rfl] at r7
  have canon7 : canonical (a.b.entry+1125) = true :=
    (e.executable _ (g.site (d := 1125) (by rw [size os];decide))).2
  have target7 : u7.rip+6+905 = a.b.entry+1125 := by
    rw [p7];simp only [BitVec.add_assoc];rfl
  erw [target7,Cpu.setRipChecked,if_pos canon7] at r7
  let u8 := {u7 with rip := a.b.entry+1125}
  change Path engine os.profile a.b [⟨u7.rip,6,[]⟩] u7 u8 at r7
  rw [p7] at r7
  have f8 : Framed a u8 := f7
  have p8 : u8.rip = a.b.entry+1125 := rfl
  have live8 : u8.ms = none := live
  have sp8 : u8.regs.rsp = a.b.fp os.profile := sp
  have stream8 : u8.regs.rbp = a.b.stream := stream
  have bank8 : Installed os.profile a.b (bytes a.initial.mem) (bytes u8.mem) (staged a) := bank
  have amb8 : Quic.HeapFree.X86_64.ambient u8 = Quic.HeapFree.X86_64.ambient a.initial := amb
  clear_value u8
  have bank := bank8
  have live := live8
  have sp := sp8
  have stream := stream8
  have amb := amb8
  have r8 := at_inst1125 (s := u8) e f8 live p8
  let u9 := inst1125 u8
  change Path engine os.profile a.b [⟨u8.rip,2,[]⟩] u8 u9 at r8
  rw [p8] at r8
  have f9 : Framed a u9 := f8
  have p9 : u9.rip = a.b.entry+1127 := by
    change u8.rip+2 = _
    rw [p8,BitVec.add_assoc];rfl
  have gate : Path engine os.profile a.b (deferredLog a.b) u0 u9 :=
    r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append r8)))))))
  refine ⟨s,u9,beg,prep.append gate,bank,f9,live,p9,sp,amb,bank.value 0 _ (by simp [staged]),rfl,?_⟩
  exact ⟨fun i v mem => bank.value i v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))⟩

end Quic.StreamTell.X86_64
