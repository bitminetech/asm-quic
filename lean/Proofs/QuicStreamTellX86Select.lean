import Proofs.QuicStreamTellX86Budget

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

private theorem atMost (x y : Address) (f : Flags) :
    Cc.be.eval (Flags.sub .q x y f) = decide (x.toNat ≤ y.toNat) := by
  have h : Cc.be.eval (Flags.sub .q x y f) =
      (Cc.b.eval (Flags.sub .q x y f) || Cc.e.eval (Flags.sub .q x y f)) := by simp [Cc.eval]
  rw [h,unsignedBelow,cursorEq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,decide_eq_true_eq,← BitVec.toNat_inj]
  omega

def selectAllLog (b : Buffers) : List Event :=
  [⟨b.entry+302,3,[]⟩,
   ⟨b.entry+305,2,[]⟩]

theorem selectAllScope (e : Loaded l a) : Scoped os.profile a.b (selectAllLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 302)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 305)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def selectCapLog (b : Buffers) : List Event :=
  [⟨b.entry+302,3,[]⟩,
   ⟨b.entry+305,2,[]⟩,
   ⟨b.entry+307,3,[]⟩]

theorem selectCapScope (e : Loaded l a) : Scoped os.profile a.b (selectCapLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 302)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 305)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 307)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def sizePC : Nat := 310
def selectLog (b : Buffers) (room len : Nat) :=
  if len ≤ budget room then selectAllLog b else selectCapLog b

theorem selectScope (e : Loaded l a) (room len : Nat) :
    Scoped os.profile a.b (selectLog a.b room len) := by
  unfold selectLog
  split
  · exact selectAllScope e
  · exact selectCapScope e

theorem selectLength (e : Loaded l a) {u0 : Cpu} {room len : Nat} {off ptr : Address}
    (act : Active a u0 selectPC)
    (small : room < 2^64) (sizeBound : len < 2^64)
    (head : HeadReg u0 off) (base : BlockReg u0 ptr)
    (high : u0.regs.rax = BitVec.ofNat 64 (budget room)) (n : u0.regs.rcx = BitVec.ofNat 64 len) :
    ∃ t, Path engine os.profile a.b (selectLog a.b room len) u0 t ∧
      (bytes t.mem) = (bytes u0.mem) ∧ Active a t sizePC ∧
      HeadReg t off ∧ BlockReg t ptr ∧ t.regs.rcx = BitVec.ofNat 64 (portion room len) := by
  have compare : (BitVec.ofNat 64 len).toNat ≤ (BitVec.ofNat 64 (budget room)).toNat ↔
      len ≤ budget room := choosePortion small sizeBound
  have p0 : u0.rip = a.b.entry+302 := act.pc
  have r0 := at_inst302 (s := u0) e act.frame act.live p0
  let u1 := inst302 u0
  change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+305 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have test : Cc.be.eval u1.flags = decide (len ≤ budget room) := by
    change Cc.be.eval (Flags.sub .q u0.regs.rcx u0.regs.rax u0.flags) = _
    rw [atMost,n,high]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,compare])
  have r1 := at_inst305 (s := u1) e act.frame act.live p1
  simp only [inst305,test,decide_eq_true_eq] at r1
  by_cases h : len ≤ budget room
  · rw [selectLog,if_pos h,portion,Nat.min_eq_left h]
    rw [if_pos h] at r1
    have canon := (e.executable _ (e.geometry.site (d := 310) (by rw [size os];decide))).2
    have eq : u1.rip+2+3 = a.b.entry+310 := by rw [p1];simp only [BitVec.add_assoc];rfl
    erw [eq,Cpu.setRipChecked,if_pos canon] at r1
    let u2 := {u1 with rip := a.b.entry+310}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 u2 at r1
    rw [p1] at r1
    exact ⟨u2,r0.append r1,rfl,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.stream,
      act.connection,act.live,act.direction,act.ambient⟩,head,base,n⟩
  · rw [selectLog,if_neg h,portion,Nat.min_eq_right (by omega)]
    rw [if_neg h] at r1
    let u2 := {u1 with rip := u1.rip+2}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+307 := by
      change u1.rip+2 = _
      rw [p1,BitVec.add_assoc];rfl
    have r2 := at_inst307 (s := u2) e act.frame act.live p2
    let u3 := inst307 u2
    change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
    rw [p2] at r2
    have p3 : u3.rip = a.b.entry+310 := by
      change u2.rip+3 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),rfl,⟨act.frame,p3,act.sp,act.arena,act.actions,act.stream,
      act.connection,act.live,act.direction,act.ambient⟩,head,base,high⟩

end Quic.StreamTell.X86_64
