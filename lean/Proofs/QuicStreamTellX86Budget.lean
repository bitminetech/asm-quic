import Proofs.QuicStreamTellPortion
import Proofs.QuicStreamTellX86PortionSites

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

def limitLog (b : Buffers) (x : Segment) : List Event :=
  [⟨b.entry+290,4,[]⟩,
   ⟨b.entry+294,4,[]⟩,
   ⟨b.entry+298,4,[(.read,blockPtr b x+16,8)]⟩]

theorem limitScope (e : Loaded l a) {x : Segment} (span : BlockSpan a.b x) : Scoped os.profile a.b (limitLog a.b x) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 290)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 294)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 298)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,blockPtr a.b x+16,8)) (show reads os.profile a.b (blockPtr a.b x+16) 8 from .inl (span.field g (d := 16) (by decide))))) ?_
  exact .empty

def selectPC : Nat := 302

theorem readLimit (e : Loaded l a) {u0 : Cpu} {room : Nat} {x : Segment}
    (act : Active a u0 (roomFitsPC .data))
    (enough : 40 ≤ room) (available : u0.regs.rax = BitVec.ofNat 64 room)
    (head : HeadReg u0 (BitVec.ofNat 64 x.block)) (ptr : BlockReg u0 (blockPtr a.b x))
    (span : BlockSpan a.b x)
    (len : Quic.StreamFree.Registered.wordAt (bytes u0.mem) (blockPtr a.b x+16) = BitVec.ofNat 64 x.data.length) :
    ∃ t, Path engine os.profile a.b (limitLog a.b x) u0 t ∧
      (bytes t.mem) = (bytes u0.mem) ∧ Active a t selectPC ∧
      HeadReg t (BitVec.ofNat 64 x.block) ∧ BlockReg t (blockPtr a.b x) ∧
      t.regs.rax = BitVec.ofNat 64 (budget room) ∧ t.regs.rcx = BitVec.ofNat 64 x.data.length := by
  have g := e.geometry
  have rd := span.field g (d := 16) (by decide)
  have p0 : u0.rip = a.b.entry+290 := act.pc
  have fit : (blockPtr a.b x+16).toNat+8 ≤ 2^64 := subvalid g.state rd
  have r0 := at_inst290 (s := u0) e act.frame act.live p0
  let u1 := inst290 u0
  change Path engine os.profile a.b [⟨u0.rip,4,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+294 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst294 (s := u1) e act.frame act.live p1
  let u2 := inst294 u1
  change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+298 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have base : u2.regs.r13 = blockPtr a.b x := ptr
  have length : u2.mem.readSize .q (u2.regs.r13+16) = BitVec.ofNat 64 x.data.length := by
    rw [base,read_word _ _ fit];exact len
  have r2 := at_inst298 (s := u2) e act.frame act.live p2
  let u3 := inst298 u2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,4,[(.read,u2.regs.r13+16,8)]⟩] u2 u3 at r2
  rw [p2,base] at r2
  have p3 : u3.rip = a.b.entry+302 := by
    change u2.rip+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have high : u3.regs.rax = BitVec.ofNat 64 (budget room) := by
    change (u0.regs.rax &&& (-8))-32 = _
    rw [available,budgetWord enough]
  exact ⟨u3,r0.append (r1.append r2),rfl,⟨act.frame,p3,act.sp,act.arena,act.actions,act.stream,
    act.connection,act.live,act.direction,act.ambient⟩,head,ptr,high,length⟩

end Quic.StreamTell.X86_64
