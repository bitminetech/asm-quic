import Proofs.QuicOnAckReadWord
import Proofs.QuicOnAckX86RequestSites
import Proofs.QuicOnAckX86Prologue

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

structure Active (a : Invocation os) (q : Request) (t : Cpu) (i : Nat) : Prop where
  frame : Framed a t
  pc : t.rip = a.b.entry + BitVec.ofNat 64 i
  sp : t.regs.rsp = a.b.fp os.profile
  arena : t.regs.r15 = a.b.arena
  ranges : t.regs.r12 = a.b.ranges
  space : t.regs.rbp = q.space
  count : t.regs.r13 = q.count
  connection : t.regs.rbx = a.b.connection
  live : t.ms = none
  direction : t.flags.df = false
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient a.initial

def setupLog (b : Buffers) : List Event :=
  [⟨b.entry+14,3,[]⟩,
   ⟨b.entry+17,3,[(.read,b.request,8)]⟩,
   ⟨b.entry+20,3,[]⟩,
   ⟨b.entry+23,4,[(.read,b.request+8,8)]⟩,
   ⟨b.entry+27,3,[]⟩,
   ⟨b.entry+30,4,[(.read,b.request+16,8)]⟩,
   ⟨b.entry+34,4,[(.read,b.request+24,8)]⟩]

theorem setupScope (e : Loaded l a) : Scoped os.profile a.b (setupLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 14)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 17)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request,8)) (by simpa using g.requestRead (d := 0) (n := 8) (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 20)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 23)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+8,8)) (g.requestRead (d := 8) (n := 8) (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 27)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 30)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+16,8)) (g.requestRead (d := 16) (n := 8) (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 34)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+24,8)) (g.requestRead (d := 24) (n := 8) (by decide) (by decide)))) ?_
  exact .empty

theorem setup (e : Loaded l a) {q : Request}
    (input : Arguments a.b (bytes a.initial.mem) q) (c : Children Cpu) :
    ∃ s t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (initLog os.profile a.b).map Observation.step) a.initial s ∧
      Path engine os.profile a.b (setupLog a.b) s t ∧
      Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (initialSlots a.initial) ∧
      t.regs.rcx = q.delay ∧ Active a q t 38 := by
  obtain ⟨u0,beg,f0,bank,sp,p0,arena,request,ranges,live,df,amb⟩ := prologue e c
  have g := e.geometry
  have args := bank.arguments g input
  have fit : a.b.request.toNat + 8 ≤ 2^64 := by simpa using g.requestFit (d := 0) (by decide)
  have r0 := at_inst14 (s := u0) e f0 live p0
  let u1 := inst14 u0
  change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+17 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have loc1 : u1.regs.rsi = a.b.request := request
  have val0 : u1.mem.readSize .q (u1.regs.rsi) = BitVec.ofNat 64 a.b.conn := by
    erw [loc1,read_word _ _ fit]
    exact args.conn
  have r1 := at_inst17 (s := u1) e f0 live p1
  let u2 := inst17 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,3,[(.read,u1.regs.rsi,8)]⟩] u1 u2 at r1
  rw [p1,loc1] at r1
  have p2 : u2.rip = a.b.entry+20 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst20 (s := u2) e f0 live p2
  let u3 := inst20 u2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+23 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  have loc3 : u3.regs.rsi = a.b.request := request
  have val8 : u3.mem.readSize .q (u3.regs.rsi + 8) = q.space := by
    erw [loc3,read_word _ _ (g.requestFit (d := 8) (by decide))]
    exact args.space
  have r3 := at_inst23 (s := u3) e f0 live p3
  let u4 := inst23 u3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,4,[(.read,u3.regs.rsi+8,8)]⟩] u3 u4 at r3
  rw [p3,loc3] at r3
  have p4 : u4.rip = a.b.entry+27 := by
    change u3.rip+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst27 (s := u4) e f0 live p4
  let u5 := inst27 u4
  change Path engine os.profile a.b [⟨u4.rip,3,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have p5 : u5.rip = a.b.entry+30 := by
    change u4.rip+3 = _
    rw [p4,BitVec.add_assoc];rfl
  have loc5 : u5.regs.rsi = a.b.request := request
  have val16 : u5.mem.readSize .q (u5.regs.rsi + 16) = q.count := by
    erw [loc5,read_word _ _ (g.requestFit (d := 16) (by decide))]
    exact args.count
  have r5 := at_inst30 (s := u5) e f0 live p5
  let u6 := inst30 u5
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r5
  change Path engine os.profile a.b [⟨u5.rip,4,[(.read,u5.regs.rsi+16,8)]⟩] u5 u6 at r5
  rw [p5,loc5] at r5
  have p6 : u6.rip = a.b.entry+34 := by
    change u5.rip+4 = _
    rw [p5,BitVec.add_assoc];rfl
  have loc6 : u6.regs.rsi = a.b.request := request
  have val24 : u6.mem.readSize .q (u6.regs.rsi + 24) = q.delay := by
    erw [loc6,read_word _ _ (g.requestFit (d := 24) (by decide))]
    exact args.delay
  have r6 := at_inst34 (s := u6) e f0 live p6
  let u7 := inst34 u6
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r6
  change Path engine os.profile a.b [⟨u6.rip,4,[(.read,u6.regs.rsi+24,8)]⟩] u6 u7 at r6
  rw [p6,loc6] at r6
  have p7 : u7.rip = a.b.entry+38 := by
    change u6.rip+4 = _
    rw [p6,BitVec.add_assoc];rfl
  have conn : u7.regs.rbx = a.b.connection := by
    change u1.mem.readSize .q u1.regs.rsi + u0.regs.rdi = _
    rw [val0,arena,BitVec.add_comm];rfl
  exact ⟨u0,u7,beg,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),bank,val24,
    f0,p7,sp,arena,ranges,val8,val16,conn,live,df,amb⟩

end Quic.OnAck.X86_64
