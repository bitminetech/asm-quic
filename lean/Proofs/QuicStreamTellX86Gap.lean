import Proofs.QuicStreamTellX86Head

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

def gapLog (b : Buffers) (x : Segment) : List Event :=
  [⟨b.entry+236,4,[]⟩,
   ⟨b.entry+240,4,[(.read,blockPtr b x+8,8)]⟩,
   ⟨b.entry+244,7,[(.read,b.stream+312,8)]⟩,
   ⟨b.entry+251,6,[]⟩]

theorem gapScope (e : Loaded l a) {x : Segment} (span : BlockSpan a.b x) : Scoped os.profile a.b (gapLog a.b x) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 236)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 240)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,blockPtr a.b x+8,8)) (show reads os.profile a.b (blockPtr a.b x+8) 8 from .inl (span.field g (d := 8) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 244)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+312,8)) (show reads os.profile a.b (a.b.stream+312) 8 from .inl (g.streamRead (d := 312) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 251)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem cursorEq (x y : Val) (f : Flags) :
    Cc.e.eval (Flags.sub .q x y f) = decide (x = y) := by
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,Value.trunc,Size.mask,mask]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq]
  bv_omega

def gapPC (v w : Address) := if v = w then roomStart .data else finalPC

def BlockReg (t : Cpu) (addr : Address) := t.regs.r13 = addr

theorem checkGap (e : Loaded l a) {u0 : Cpu} {v w : Address} {x : Segment}
    (act : Active a u0 inspectPC)
    (head : HeadReg u0 (BitVec.ofNat 64 x.block)) (span : BlockSpan a.b x)
    (offset : Quic.StreamFree.Registered.wordAt (bytes u0.mem) (blockPtr a.b x+8) = v)
    (cursor : Quic.StreamFree.Registered.wordAt (bytes u0.mem) (a.b.stream+312) = w) :
    ∃ t, Path engine os.profile a.b (gapLog a.b x) u0 t ∧
      (bytes t.mem) = (bytes u0.mem) ∧ Active a t (gapPC v w) ∧
      HeadReg t (BitVec.ofNat 64 x.block) ∧ BlockReg t (blockPtr a.b x) := by
  have g := e.geometry
  have off := span.field g (d := 8) (by decide)
  have cur := g.streamRead (n := 8) (d := 312) (by decide) (by decide)
  have p0 : u0.rip = a.b.entry+236 := act.pc
  have val : u0.mem.readSize .q (blockPtr a.b x+8) = v := by
    have fit : (blockPtr a.b x+8).toNat+8 ≤ 2^64 := subvalid g.state off
    rw [read_word _ _ fit];exact offset
  have endVal : u0.mem.readSize .q (a.b.stream+312) = w := by
    have fit : (a.b.stream+312).toNat+8 ≤ 2^64 := subvalid g.state cur
    rw [read_word _ _ fit];exact cursor
  have r0 := at_inst236 (s := u0) e act.frame act.live p0
  let u1 := inst236 u0
  change Path engine os.profile a.b [⟨u0.rip,4,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+240 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have ptr : u1.regs.r13 = blockPtr a.b x := by
    change u0.regs.r15+u0.regs.r12 = _
    unfold HeadReg at head
    rw [act.arena,head];rfl
  have r1 := at_inst240 (s := u1) e act.frame act.live p1
  let u2 := inst240 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,4,[(.read,u1.regs.r13+8,8)]⟩] u1 u2 at r1
  rw [p1,ptr] at r1
  have p2 : u2.rip = a.b.entry+244 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have base : u2.regs.rbp = a.b.stream := act.stream
  have r2 := at_inst244 (s := u2) e act.frame act.live p2
  let u3 := inst244 u2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,7,[(.read,u2.regs.rbp+312,8)]⟩] u2 u3 at r2
  rw [p2,base] at r2
  have p3 : u3.rip = a.b.entry+251 := by
    change u2.rip+7 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst251 (s := u3) e act.frame act.live p3
  have test : Cc.ne.eval u3.flags = (! decide (v = w)) := by
    change (! Cc.e.eval (Flags.sub .q (u1.mem.readSize .q (u1.regs.r13+8))
      (u2.mem.readSize .q (u2.regs.rbp+312)) u2.flags)) = _
    rw [cursorEq,ptr,base]
    change (! decide (u0.mem.readSize .q (blockPtr a.b x+8) = u0.mem.readSize .q (a.b.stream+312))) = _
    rw [val,endVal]
  rw [inst251,test] at r3
  by_cases h : v = w
  · rw [gapPC,if_pos h]
    rw [if_neg (by rw [decide_eq_true h];decide)] at r3
    let u4 := {u3 with rip := u3.rip+6}
    change Path engine os.profile a.b [⟨u3.rip,6,[]⟩] u3 u4 at r3
    rw [p3] at r3
    have last : u4.rip = a.b.entry+257 := by
      change u3.rip+6 = _
      rw [p3,BitVec.add_assoc];rfl
    exact ⟨u4,r0.append (r1.append (r2.append (r3))),rfl,
      ⟨act.frame,last,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,head,ptr⟩
  · rw [gapPC,if_neg h]
    rw [if_pos (by rw [decide_eq_false h];decide)] at r3
    have canon := (e.executable _ (g.site (d := 525) (by rw [size os];decide))).2
    have eq : u3.rip+6+268 = a.b.entry+525 := by rw [p3];simp only [BitVec.add_assoc];rfl
    erw [eq,Cpu.setRipChecked,if_pos canon] at r3
    let u4 := {u3 with rip := a.b.entry+525}
    change Path engine os.profile a.b [⟨u3.rip,6,[]⟩] u3 u4 at r3
    rw [p3] at r3
    have last : u4.rip = a.b.entry+525 := rfl
    exact ⟨u4,r0.append (r1.append (r2.append (r3))),rfl,
      ⟨act.frame,last,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,head,ptr⟩

end Quic.StreamTell.X86_64
