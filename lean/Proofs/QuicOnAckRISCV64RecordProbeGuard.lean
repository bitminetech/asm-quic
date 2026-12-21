import Proofs.QuicOnAckRISCV64RangeOps
import Proofs.QuicOnAckRanges
import Proofs.QuicOnAckRISCV64LookupSites
import Proofs.QuicOnAckRISCV64RetireSites

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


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

structure Cursor (l : Load .linuxRV) (a : Invocation) (q : Request) (m : Bytes) (v : Held)
    (t : RAMMachine) (pc i : Nat) : Prop where
  active : Active l a q t pc
  mem : bytes a t = m
  pn : HasWord t 6 v.pn
  ptr : HasWord t 10 v.ptr
  progress : HasWord t 22 v.progress
  info : HasWord t 5 v.info
  flags : HasWord t 23 v.flags
  selected : HasWord t 24 v.selected
  index : HasWord t 7 (BitVec.ofNat 64 i)

variable {v : Held} {i : Nat} {row : Range}

def guardLog (b : Buffers) : List Event :=
  [⟨address b.entry 340,fetchWidth (address b.entry 340) 340,[]⟩]

theorem guardScope (e : Loaded l a) : Scoped .linuxRV a.b (guardLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 340)
    (by change 340 + _ ≤ 752;have := (fw 340).2;omega) (fw 340).1 noAccess) ?_
  exact .empty

theorem guardIndex (e : Loaded l a) (h : Cursor l a q m v s 340 i) (bound : i ≤ q.count.toNat) :
    ∃ t, Path engine .linuxRV a.b (guardLog a.b) s t ∧
      Cursor l a q m v t (if q.count.toNat ≤ i then 274 else 344) i := by
  have g := e.geometry
  have act := h.active
  have small : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bound q.count.isLt)]
  let u0 := s
  have br := one_branch e act.atSite (lhs := 7) (rhs := 20) (target := 274) (by decide +kernel)
    (inst340 s (e.controls _ act.atSite.frame).2.2)
    .ge (-66) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    h.index act.count rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,small,decide_eq_true_eq] at br
  by_cases take : q.count.toNat ≤ i
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 340 s (address l.actualEntry 274)
    have run := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 340,
      fetchWidth (address l.actualEntry 340) 340,[]⟩] s t at run
    rw [← e.located.entry] at run
    refine ⟨t,run,⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.mem,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals apply jump_keeps _ (by decide) (by decide)
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.pn
    · exact h.ptr
    · exact h.progress
    · exact h.info
    · exact h.flags
    · exact h.selected
    · exact h.index
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 340 s
    have run := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 340,
      fetchWidth (address l.actualEntry 340) 340,[]⟩] s t at run
    rw [← e.located.entry] at run
    refine ⟨t,run,⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.mem,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals apply skip_keeps _ (by decide) (by decide)
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.pn
    · exact h.ptr
    · exact h.progress
    · exact h.info
    · exact h.flags
    · exact h.selected
    · exact h.index

end RecordProbe
end Quic.OnAck.RISCV64
