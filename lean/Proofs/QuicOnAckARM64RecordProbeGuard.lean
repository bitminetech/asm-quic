import Proofs.QuicOnAckARM64Tests
import Proofs.QuicOnAckRanges
import Proofs.QuicOnAckARM64LookupSites
import Proofs.QuicOnAckARM64RetireSites

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

namespace RecordProbe
structure Held where
  pn : Address
  ptr : Address
  progress : Address
  info : Address
  flags : Address
  selected : Address

structure Cursor (a : Invocation os) (q : Request) (m : Bytes) (v : Held)
    (t : Arm64.State) (pc i : Nat) : Prop where
  active : Active a q t pc
  mem : bytes t.mem = m
  pn : reg t 10 = v.pn
  ptr : reg t 0 = v.ptr
  progress : reg t 24 = v.progress
  info : reg t 9 = v.info
  flags : reg t 25 = v.flags
  selected : reg t 26 = v.selected
  index : reg t 11 = (BitVec.ofNat 64 i)

variable {v : Held} {i : Nat} {row : Range}

def guardLog (b : Buffers) : List Event :=
  [⟨b.entry+404,4,[]⟩,
   ⟨b.entry+408,4,[]⟩]

theorem guardScope (e : Loaded l a) : Scoped os.profile a.b (guardLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 404)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 408)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem guardIndex (e : Loaded l a) (h : Cursor a q m v s 404 i) (bound : i ≤ q.count.toNat) :
    ∃ t, Path engine os.profile a.b (guardLog a.b) s t ∧
      Cursor a q m v t (if q.count.toNat ≤ i then 324 else 412) i := by
  have g := e.geometry
  have act := h.active
  have small : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bound q.count.isLt)]
  let u0 := s
  have p0 : u0.pc = a.b.entry+404 := act.pc
  have r0 := at_inst404 (s := u0) e act.frame act.live p0
  let u1 := inst404 u0
  change Path engine os.profile a.b [⟨a.b.entry+404,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+408 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have test : ConditionHolds .CS u1.pstate = decide (q.count.toNat ≤ i) := by
    change ConditionHolds .CS (AddWithCarry64 (reg s 11) (~~~(reg s 22)) true).2 = _
    rw [unsignedCarry,h.index,act.count,small]
  have r1 := at_inst408 (s := u1) e act.frame act.live p1
  simp only [inst408,test,decide_eq_true_eq] at r1
  by_cases take : q.count.toNat ≤ i
  · rw [if_pos take] at r1 ⊢
    have tgt : u1.pc+(-84) = a.b.entry+324 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+324}
    change Path engine os.profile a.b [⟨a.b.entry+408,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.mem,h.pn,h.ptr,h.progress,h.info,h.flags,h.selected,h.index⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.pc+(4) = a.b.entry+412 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+412}
    change Path engine os.profile a.b [⟨a.b.entry+408,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.mem,h.pn,h.ptr,h.progress,h.info,h.flags,h.selected,h.index⟩

end RecordProbe
end Quic.OnAck.ARM64
