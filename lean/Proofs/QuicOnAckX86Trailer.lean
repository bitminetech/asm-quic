import Proofs.QuicOnAckX86HistoryGuard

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

variable {s : Cpu}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

def trailerLog (b : Buffers) : List Event :=
  [⟨b.entry+182,7,[(.read,b.connection+2200,8)]⟩,
   ⟨b.entry+189,4,[]⟩,
   ⟨b.entry+193,3,[]⟩,
   ⟨b.entry+196,3,[]⟩]

theorem trailerScope (e : Loaded l a) : Scoped os.profile a.b (trailerLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 182)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2200,8)) (.inl (g.connHit (d := 2200) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 189)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 193)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 196)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem locateTrailer (e : Loaded l a) (h : Sweep a q k m u z s 182)
    (sentBase : s.regs.r9 = (sent a.b u)) :
    ∃ t, Path engine os.profile a.b (trailerLog a.b) s t ∧
      Sweep a q k m u z t 199 ∧ t.regs.rax = (trailer a.b u) := by
  have g := e.geometry
  have act := h.active
  have hit := g.connHit (d := 2200) (n := 8) (by decide) (by decide)
  have fit := subvalid g.state hit
  let u0 := s
  have val : s.mem.readSize .q (s.regs.rbx+2200) = capacity a.b u := by
    erw [act.connection,read_word _ _ fit]
    exact h.bank.field g (d := 2200) (by decide)
  have p0 : u0.rip = a.b.entry+182 := act.pc
  have r0 := at_inst182 (s := u0) e act.frame act.live p0
  let u1 := inst182 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,7,[(.read,u0.regs.rbx+2200,8)]⟩] u0 u1 at r0
  rw [p0,act.connection] at r0
  have p1 : u1.rip = a.b.entry+189 := by
    change u0.rip+7 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst189 (s := u1) e act.frame act.live p1
  let u2 := inst189 u1
  change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+193 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst193 (s := u2) e act.frame act.live p2
  let u3 := inst193 u2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+196 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst196 (s := u3) e act.frame act.live p3
  let u4 := inst196 u3
  change Path engine os.profile a.b [⟨u3.rip,3,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+199 := by
    change u3.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  refine ⟨u4,r0.append (r1.append (r2.append (r3))),⟨⟨act.frame,p4,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank⟩,?_⟩
  change ((s.mem.readSize .q (s.regs.rbx+2200) <<< 7) + s.regs.r9) + s.regs.r15 = _
  rw [val,sentBase,act.arena,BitVec.add_comm _ (sent a.b u),BitVec.add_comm _ a.b.arena];rfl

def arrayLog (b : Buffers) (v : Address) : List Event :=
  [⟨b.entry+199,4,[(.read,v+16,8)]⟩,
   ⟨b.entry+203,3,[(.read,v,8)]⟩,
   ⟨b.entry+206,3,[]⟩]

theorem arrayScope (e : Loaded l a) (layout : Block24 a.b v) : Scoped os.profile a.b (arrayLog a.b v) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 199)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,v+16,8)) (.inl (layout.hit g (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 203)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,v,8)) (.inl (layout.first g)))) ?_
  refine Scoped.cons (g.observed (d := 206)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem locateArray (e : Loaded l a) (h : Sweep a q k m u z s 199)
    (pointer : s.regs.rax = (trailer a.b u)) (layout : Block24 a.b (trailer a.b u)) :
    ∃ t, Path engine os.profile a.b (arrayLog a.b (trailer a.b u)) s t ∧
      Walking a q k m u z (historyBase a.b u) (historyCount a.b u) t 209 := by
  have g := e.geometry
  have act := h.active
  have hit0 := layout.hit g (d := 16) (by decide)
  have hit1 := layout.first g
  have fit0 := subvalid g.state hit0
  have fit1 := subvalid g.state hit1
  let u0 := s
  have left : s.mem.readSize .q (s.regs.rax+16) = historyCount a.b u := by
    erw [pointer,read_word _ _ fit0]
    exact h.bank.stateWord g hit0
  have base : s.mem.readSize .q (s.regs.rax) = wordAt u (trailer a.b u) := by
    erw [pointer,read_word _ _ fit1]
    exact h.bank.stateWord g hit1
  have p0 : u0.rip = a.b.entry+199 := act.pc
  have r0 := at_inst199 (s := u0) e act.frame act.live p0
  let u1 := inst199 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,u0.regs.rax+16,8)]⟩] u0 u1 at r0
  rw [p0,pointer] at r0
  have p1 : u1.rip = a.b.entry+203 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have addr : u1.regs.rax = trailer a.b u := pointer
  have r1 := at_inst203 (s := u1) e act.frame act.live p1
  let u2 := inst203 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,3,[(.read,u1.regs.rax,8)]⟩] u1 u2 at r1
  rw [p1,addr] at r1
  have p2 : u2.rip = a.b.entry+206 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst206 (s := u2) e act.frame act.live p2
  let u3 := inst206 u2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+209 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  refine ⟨u3,r0.append (r1.append (r2)),⟨⟨act.frame,p3,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank⟩,?_,left⟩
  change s.mem.readSize .q (s.regs.rax) + s.regs.r15 = _
  rw [base,act.arena,BitVec.add_comm];rfl

end Quic.OnAck.X86_64
