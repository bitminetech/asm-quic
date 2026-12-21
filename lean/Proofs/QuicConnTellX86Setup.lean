import Proofs.QuicConnTellReadWord
import Proofs.QuicConnTellX86GateSites
import Proofs.QuicConnTellX86Prologue

namespace Quic.ConnTell.X86_64
open X86
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

structure Active (a : Invocation os) (t : Cpu) (i : Nat) : Prop where
  frame : Framed a t
  pc : t.rip = a.b.entry + BitVec.ofNat 64 i
  sp : t.regs.rsp = a.b.fp os.profile
  arena : t.regs.r15 = a.b.arena
  actions : t.regs.r14 = a.b.actions
  reserve : t.regs.r12 = a.b.reserve
  connection : t.regs.rbx = a.b.connection
  live : t.ms = none
  direction : t.flags.df = false
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient a.initial

def setupLog (b : Buffers) : List Event :=
  [⟨b.entry+14,3,[]⟩,
   ⟨b.entry+17,3,[(.read,b.request,8)]⟩,
   ⟨b.entry+20,3,[]⟩,
   ⟨b.entry+23,3,[]⟩,
   ⟨b.entry+26,3,[]⟩]

theorem setupScope (e : Loaded l a) : Scoped os.profile a.b (setupLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 14)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 17)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request,8)) (g.argRead))) ?_
  refine Scoped.cons (g.observed (d := 20)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 23)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 26)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem setup (e : Loaded l a)
    (input : HeapAlloc.readLE (bytes a.initial.mem) a.b.request.toNat 8 = a.b.layout.conn) (c : Children Cpu) :
    ∃ s t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (initLog os.profile a.b).map Observation.step) a.initial s ∧
      Path engine os.profile a.b (setupLog a.b) s t ∧
      Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (initialSlots a.initial) ∧
      Active a t 29 := by
  obtain ⟨u0,beg,f0,bank,sp,p0,arena,request,reserve,actions,live,df,amb⟩ := prologue e c
  have g := e.geometry
  have fit : a.b.request.toNat+8 ≤ 2^64 := g.args
  have r0 := at_inst14 (s := u0) e f0 live p0
  let u1 := inst14 u0
  change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+17 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have loc : u1.regs.rsi = a.b.request := request
  have value : u1.mem.readSize .q u1.regs.rsi = BitVec.ofNat 64 a.b.layout.conn := by
    rw [loc,read_word _ _ fit]
    exact bank.conn g input
  have r1 := at_inst17 (s := u1) e f0 live p1
  let u2 := inst17 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,3,[(.read,u1.regs.rsi,8)]⟩] u1 u2 at r1
  rw [p1,loc] at r1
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
  have r3 := at_inst23 (s := u3) e f0 live p3
  let u4 := inst23 u3
  change Path engine os.profile a.b [⟨u3.rip,3,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+26 := by
    change u3.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst26 (s := u4) e f0 live p4
  let u5 := inst26 u4
  change Path engine os.profile a.b [⟨u4.rip,3,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have p5 : u5.rip = a.b.entry+29 := by
    change u4.rip+3 = _
    rw [p4,BitVec.add_assoc];rfl
  have conn : u5.regs.rbx = a.b.connection := by
    change u1.mem.readSize .q u1.regs.rsi + u0.regs.rdi = _
    rw [value,arena,BitVec.add_comm];rfl
  exact ⟨u0,u5,beg,r0.append (r1.append (r2.append (r3.append r4))),bank,
    f0,p5,sp,arena,actions,reserve,conn,live,df,amb⟩

end Quic.ConnTell.X86_64
