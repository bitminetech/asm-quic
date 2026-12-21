import Proofs.QuicStreamTellX86FrontSites
import Proofs.QuicStreamTellFrontKeep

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

def headLog (b : Buffers) : List Event :=
  [⟨b.entry+220,7,[(.read,b.stream+304,8)]⟩,
   ⟨b.entry+227,3,[]⟩,
   ⟨b.entry+230,6,[]⟩]

theorem headScope (e : Loaded l a) : Scoped os.profile a.b (headLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 220)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+304,8)) (show reads os.profile a.b (a.b.stream+304) 8 from .inl (g.streamRead (d := 304) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 227)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 230)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem testHead (v : Address) (u : Bool) (f : Flags) :
    Cc.e.eval (Flags.logic .q (v &&& v) u f) = decide (v = 0) := by
  have mask : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,mask,BitVec.and_self]

def finalPC : Nat := 525
def inspectPC : Nat := 236
def headPC (v : Address) := if v = 0 then finalPC else inspectPC
def HeadReg (t : Cpu) (v : Address) := t.regs.r12 = v

theorem loadHead (e : Loaded l a) {u0 : Cpu} {v : Address}
    (act : Active a u0 receivePC)
    (word : Quic.StreamFree.Registered.wordAt (bytes u0.mem) (a.b.stream+304) = v) :
    ∃ t, Path engine os.profile a.b (headLog a.b) u0 t ∧
      (bytes t.mem) = (bytes u0.mem) ∧ Active a t (headPC v) ∧ HeadReg t v := by
  have g := e.geometry
  have rd := g.streamRead (n := 8) (d := 304) (by decide) (by decide)
  have p0 : u0.rip = a.b.entry+220 := act.pc
  have addr := act.stream
  have val : u0.mem.readSize .q (u0.regs.rbp+304) = v := by
    have fit : (a.b.stream+304).toNat+8 ≤ 2^64 := subvalid g.state rd
    rw [addr,read_word _ _ fit]
    exact word
  have r0 := at_inst220 (s := u0) e act.frame act.live p0
  let u1 := inst220 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,7,[(.read,u0.regs.rbp+304,8)]⟩] u0 u1 at r0
  rw [p0,addr] at r0
  have p1 : u1.rip = a.b.entry+227 := by
    change u0.rip+7 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst227 (s := u1) e act.frame act.live p1
  let u2 := inst227 u1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+230 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst230 (s := u2) e act.frame act.live p2
  have test : Cc.e.eval u2.flags = decide (v = 0) := by
    rw [← val];exact testHead _ _ _
  simp only [inst230,test,decide_eq_true_eq] at r2
  by_cases h : v = 0
  · rw [headPC,if_pos h]
    rw [if_pos h] at r2
    have canon := (e.executable _ (g.site (d := 525) (by rw [size os];decide))).2
    have eq : u2.rip+6+289 = a.b.entry+525 := by rw [p2];simp only [BitVec.add_assoc];rfl
    erw [eq,Cpu.setRipChecked,if_pos canon] at r2
    let u3 := {u2 with rip := a.b.entry+525}
    change Path engine os.profile a.b [⟨u2.rip,6,[]⟩] u2 u3 at r2
    rw [p2] at r2
    have p3 : u3.rip = a.b.entry+525 := rfl
    exact ⟨u3,r0.append (r1.append r2),rfl,⟨act.frame,p3,act.sp,act.arena,act.actions,
      act.stream,act.connection,act.live,act.direction,act.ambient⟩,val⟩
  · rw [headPC,if_neg h]
    rw [if_neg h] at r2
    let u3 := {u2 with rip := u2.rip+6}
    change Path engine os.profile a.b [⟨u2.rip,6,[]⟩] u2 u3 at r2
    rw [p2] at r2
    have p3 : u3.rip = a.b.entry+236 := by
      change u2.rip+6 = _
      rw [p2,BitVec.add_assoc];rfl
    exact ⟨u3,r0.append (r1.append r2),rfl,⟨act.frame,p3,act.sp,act.arena,act.actions,
      act.stream,act.connection,act.live,act.direction,act.ambient⟩,val⟩

end Quic.StreamTell.X86_64
