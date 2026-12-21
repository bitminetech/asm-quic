import Proofs.QuicOnAckX86GrowthLoop
import Proofs.QuicOnAckTrim
import Proofs.QuicOnAckX86TimerSites

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 900000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

open Quic.DetectLoss.Registered (Ring)
variable {ring : Ring} {count : Nat}

structure TidyRegs (a : Invocation os) (ring : Ring) (s : Cpu) : Prop where
  metadata : s.regs.rdi = (a.b.connection+2200)
  records : s.regs.rsi = (recordBase a.b ring)

def prepareTidyLog (b : Buffers) : List Event :=
  [⟨b.entry+821,7,[]⟩,
   ⟨b.entry+828,7,[(.read,b.connection+2192,8)]⟩,
   ⟨b.entry+835,3,[]⟩]

theorem prepareTidyScope (e : Loaded l a) : Scoped os.profile a.b (prepareTidyLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 821)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 828)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2192,8)) (.inl (g.connHit (d := 2192) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 835)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


private theorem finishArgs (h : Sweep a q k m u z s 835) (view : RingView a.b u ring count)
    (pc : (inst835 s).rip = a.b.entry+838)
    (ptr : s.regs.rdi = a.b.connection+2200) (val : s.regs.rsi = sent a.b u) :
    Sweep a q k m u z (inst835 s) 838 ∧ TidyRegs a ring (inst835 s) := by
  have act := h.active
  refine ⟨⟨⟨act.frame,pc,act.sp,act.arena,act.ranges,act.space,act.count,
    act.connection,act.live,act.direction,act.ambient⟩,h.bank⟩,⟨ptr,?_⟩⟩
  change s.regs.rsi+s.regs.r15 = _
  rw [val,act.arena,BitVec.add_comm,view.records]

private theorem readTidy (e : Loaded l a)
    (h : Sweep a q k m u z s 828) (view : RingView a.b u ring count)
    (ptr : s.regs.rdi = a.b.connection+2200) :
    ∃ t, Path engine os.profile a.b
      [⟨a.b.entry+828,7,[(.read,a.b.connection+2192,8)]⟩,⟨a.b.entry+835,3,[]⟩] s t ∧
      Sweep a q k m u z t 838 ∧ TidyRegs a ring t := by
  have g := e.geometry
  have act := h.active
  have hit := g.connHit (d := 2192) (n := 8) (by decide) (by decide)
  have fit := subvalid g.state hit
  let u1 := s
  have p1 : u1.rip = a.b.entry+828 := act.pc
  have val : s.mem.readSize .q (s.regs.rbx+2192) = sent a.b u := by
    rw [act.connection]
    exact (read_word s.mem (a.b.connection+2192) fit).trans (h.bank.stateWord g hit)
  have r1 := at_inst828 (s := u1) e act.frame act.live p1
  let u2 := inst828 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,7,[(.read,s.regs.rbx+2192,8)]⟩] u1 u2 at r1
  rw [p1,act.connection] at r1
  have p2 : u2.rip = a.b.entry+835 := by
    change u1.rip+7 = _
    rw [p1,BitVec.add_assoc];rfl
  have mid : Sweep a q k m u z u2 835 :=
    ⟨⟨act.frame,p2,act.sp,act.arena,act.ranges,act.space,act.count,act.connection,act.live,
      act.direction,act.ambient⟩,h.bank⟩
  have ptr2 : u2.regs.rdi = a.b.connection+2200 := ptr
  have recs : u2.regs.rsi = sent a.b u := val
  clear_value u2
  have r2 := at_inst835 (s := u2) e mid.active.frame mid.active.live p2
  let u3 := inst835 u2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+838 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  exact ⟨u3,r1.append r2,finishArgs mid view p3 ptr2 recs⟩

theorem prepareTidy (e : Loaded l a)
    (h : Sweep a q k m u z s 821) (view : RingView a.b u ring count) :
    ∃ t, Path engine os.profile a.b (prepareTidyLog a.b) s t ∧
      Sweep a q k m u z t 838 ∧ TidyRegs a ring t := by
  have act := h.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+821 := act.pc
  have r0 := at_inst821 (s := u0) e act.frame act.live p0
  let u1 := inst821 u0
  change Path engine os.profile a.b [⟨u0.rip,7,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+828 := by
    change u0.rip+7 = _
    rw [p0,BitVec.add_assoc];rfl
  have mid : Sweep a q k m u z u1 828 :=
    ⟨⟨act.frame,p1,act.sp,act.arena,act.ranges,act.space,act.count,act.connection,act.live,
      act.direction,act.ambient⟩,h.bank⟩
  obtain ⟨t,path,done⟩ := readTidy e mid view (congrArg (· + 2200) act.connection)
  exact ⟨t,r0.append path,done⟩

end Quic.OnAck.X86_64
