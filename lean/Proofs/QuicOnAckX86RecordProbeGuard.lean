import Proofs.QuicOnAckX86Tests
import Proofs.QuicOnAckRanges
import Proofs.QuicOnAckX86LookupSites
import Proofs.QuicOnAckX86RetireSites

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

namespace RecordProbe
structure Held where
  pn : Address
  ptr : Address
  info : Address

structure Cursor (a : Invocation os) (q : Request) (m : Bytes) (v : Held)
    (t : Cpu) (pc i : Nat) : Prop where
  active : Active a q t pc
  mem : bytes t.mem = m
  pn : t.regs.rdx = v.pn
  ptr : t.regs.rax = v.ptr
  info : t.regs.rcx = v.info
  index : t.regs.r8 = (BitVec.ofNat 64 i)

variable {v : Held} {i : Nat} {row : Range}

def guardLog (b : Buffers) : List Event :=
  [⟨b.entry+414,3,[]⟩,
   ⟨b.entry+417,2,[]⟩]

theorem guardScope (e : Loaded l a) : Scoped os.profile a.b (guardLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 414)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 417)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem guardIndex (e : Loaded l a) (h : Cursor a q m v s 414 i) (bound : i ≤ q.count.toNat) :
    ∃ t, Path engine os.profile a.b (guardLog a.b) s t ∧
      Cursor a q m v t (if q.count.toNat ≤ i then 323 else 419) i := by
  have g := e.geometry
  have act := h.active
  have small : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bound q.count.isLt)]
  let u0 := s
  have p0 : u0.rip = a.b.entry+414 := act.pc
  have r0 := at_inst414 (s := u0) e act.frame act.live p0
  let u1 := inst414 u0
  change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+417 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have test : Cc.ae.eval u1.flags = decide (q.count.toNat ≤ i) := by
    change (!Cc.b.eval (Flags.sub .q s.regs.r8 s.regs.r13 s.flags)) = _
    rw [unsignedBelow,h.index,act.count,small]
    by_cases c : q.count.toNat ≤ i
    · rw [decide_eq_true c,decide_eq_false (Nat.not_lt.mpr c)];rfl
    rw [decide_eq_false c,decide_eq_true (Nat.lt_of_not_ge c)];rfl
  have r1 := at_inst417 (s := u1) e act.frame act.live p1
  simp only [inst417,test,decide_eq_true_eq] at r1
  by_cases take : q.count.toNat ≤ i
  · rw [if_pos take] at r1 ⊢
    have canon : canonical (a.b.entry+323) = true :=
      (e.executable _ (g.site (d := 323) (by rw [size os];decide))).2
    have tgt : u1.rip+2+(-96) = a.b.entry+323 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    let t := {u1 with rip := a.b.entry+323}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.mem,h.pn,h.ptr,h.info,h.index⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.rip+(2) = a.b.entry+419 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with rip := a.b.entry+419}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.mem,h.pn,h.ptr,h.info,h.index⟩

end RecordProbe
end Quic.OnAck.X86_64
