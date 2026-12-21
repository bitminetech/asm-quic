import Proofs.QuicStreamTellARM64Head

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

def gapLog (b : Buffers) (x : Segment) : List Event :=
  [⟨b.entry+248,4,[]⟩,
   ⟨b.entry+252,4,[(.read,blockPtr b x+8,8)]⟩,
   ⟨b.entry+256,4,[(.read,b.stream+312,8)]⟩,
   ⟨b.entry+260,4,[]⟩,
   ⟨b.entry+264,4,[]⟩]

theorem gapScope (e : Loaded l a) {x : Segment} (span : BlockSpan a.b x) : Scoped os.profile a.b (gapLog a.b x) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 248)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 252)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,blockPtr a.b x+8,8)) (show reads os.profile a.b (blockPtr a.b x+8) 8 from .inl (span.field g (d := 8) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 256)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+312,8)) (show reads os.profile a.b (a.b.stream+312) 8 from .inl (g.streamRead (d := 312) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 260)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 264)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem cursorEq (x y : Address) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  simp [ConditionHolds, AddWithCarry64, ← BitVec.toNat_inj]
  have := x.isLt
  have := y.isLt
  omega

def gapPC (v w : Address) := if v = w then roomStart .data else finalPC

def BlockReg (t : Arm64.State) (addr : Address) := reg t 22 = addr

theorem checkGap (e : Loaded l a) {u0 : Arm64.State} {v w : Address} {x : Segment}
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
  have p0 : u0.pc = a.b.entry+248 := act.pc
  have val : u0.mem.read64 (blockPtr a.b x+8) = v := by
    have fit : (blockPtr a.b x+8).toNat+8 ≤ 2^64 := subvalid g.state off
    rw [read_word _ _ fit];exact offset
  have endVal : u0.mem.read64 (a.b.stream+312) = w := by
    have fit : (a.b.stream+312).toNat+8 ≤ 2^64 := subvalid g.state cur
    rw [read_word _ _ fit];exact cursor
  have r0 := at_inst248 (s := u0) e act.frame act.live p0
  let u1 := inst248 u0
  change Path engine os.profile a.b [⟨a.b.entry+248,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+252 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have ptr : reg u1 22 = blockPtr a.b x := by
    change reg u0 27+reg u0 21 = _
    unfold HeadReg at head
    rw [act.arena,head];rfl
  have r1 := at_inst252 (s := u1) e act.frame act.live p1 (act.frame.read e _ _ (by rw [ptr];exact .inl off))
  let u2 := inst252 u1
  change Path engine os.profile a.b [⟨a.b.entry+252,4,[(.read,reg u1 22+8,8)]⟩] u1 u2 at r1
  rw [ptr] at r1
  have p2 : u2.pc = a.b.entry+256 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have base : reg u2 20 = a.b.stream := act.stream
  have r2 := at_inst256 (s := u2) e act.frame act.live p2 (act.frame.read e _ _ (by rw [base];exact .inl cur))
  let u3 := inst256 u2
  change Path engine os.profile a.b [⟨a.b.entry+256,4,[(.read,reg u2 20+312,8)]⟩] u2 u3 at r2
  rw [base] at r2
  have p3 : u3.pc = a.b.entry+260 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst260 (s := u3) e act.frame act.live p3
  let u4 := inst260 u3
  change Path engine os.profile a.b [⟨a.b.entry+260,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+264 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst264 (s := u4) e act.frame act.live p4
  have test : ConditionHolds .NE u4.pstate = (! decide (v = w)) := by
    change (! ConditionHolds .EQ (AddWithCarry64 (reg u3 9) (~~~(reg u3 10)) true).2) = _
    have left : reg u3 9 = v := by
      change u0.mem.read64 (reg u1 22+8) = _
      rw [ptr,val]
    have right : reg u3 10 = w := by
      change u0.mem.read64 (reg u2 20+312) = _
      rw [base,endVal]
    rw [left,right,cursorEq]
  rw [inst264,test] at r4
  by_cases h : v = w
  · rw [gapPC,if_pos h]
    rw [if_neg (by rw [decide_eq_true h];decide)] at r4
    let u5 := {u4 with pc := u4.pc+4}
    change Path engine os.profile a.b [⟨a.b.entry+264,4,[]⟩] u4 u5 at r4
    have last : u5.pc = a.b.entry+268 := by
      change u4.pc+4 = _
      rw [p4,BitVec.add_assoc];rfl
    exact ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),rfl,
      ⟨act.frame,last,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,head,ptr⟩
  · rw [gapPC,if_neg h]
    rw [if_pos (by rw [decide_eq_false h];decide)] at r4
    let u5 := {u4 with pc := u4.pc+264}
    change Path engine os.profile a.b [⟨a.b.entry+264,4,[]⟩] u4 u5 at r4
    have last : u5.pc = a.b.entry+528 := by
      change u4.pc+264 = _
      rw [p4,BitVec.add_assoc];rfl
    exact ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),rfl,
      ⟨act.frame,last,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,head,ptr⟩

end Quic.StreamTell.ARM64
