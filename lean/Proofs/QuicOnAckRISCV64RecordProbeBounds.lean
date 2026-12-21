import Proofs.QuicOnAckRISCV64RecordProbeRead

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

variable {v : Held} {i : Nat} {row : Range}

def belowLog (b : Buffers) : List Event :=
  [⟨address b.entry 360,fetchWidth (address b.entry 360) 360,[]⟩]

theorem belowScope (e : Loaded l a) : Scoped .linuxRV a.b (belowLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 360)
    (by change 360 + _ ≤ 752;have := (fw 360).2;omega) (fw 360).1 noAccess) ?_
  exact .empty

theorem below (e : Loaded l a) (h : Cursor l a q m v s 360 (i+1))
    (data : PairData a.b m i row) (lower : HasWord s 29 (wordAt m (pair a.b i))) (upper : HasWord s 30 (wordAt m (pair a.b i+8))) :
    ∃ t, Path engine .linuxRV a.b (belowLog a.b) s t ∧
      Cursor l a q m v t (if v.pn.toNat < row.smallest then 340 else 364) (i+1) ∧
      HasWord t 30 (wordAt m (pair a.b i+8)) := by
  have act := h.active
  let u0 := s
  have br := one_bltu e act.atSite (lhs := 6) (rhs := 29)
    (target := 340) (by decide +kernel)
    (inst360 u0 (e.controls _ act.atSite.frame).2.2)
    (-20) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    h.pn lower rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [data.low,decide_eq_true_eq] at br
  by_cases take : v.pn.toNat < row.smallest
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 360 u0 (address l.actualEntry 340)
    have run := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 360,
      fetchWidth (address l.actualEntry 360) 360,[]⟩] u0 t at run
    rw [← e.located.entry] at run
    refine ⟨t,run,⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.mem,?_,?_,?_,?_,?_,?_,?_⟩,jump_keeps upper (by decide) (by decide)⟩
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
    let t := skipStep l.actualEntry 360 u0
    have run := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 360,
      fetchWidth (address l.actualEntry 360) 360,[]⟩] u0 t at run
    rw [← e.located.entry] at run
    refine ⟨t,run,⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.mem,?_,?_,?_,?_,?_,?_,?_⟩,skip_keeps upper (by decide) (by decide)⟩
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

def aboveLog (b : Buffers) : List Event :=
  [⟨address b.entry 364,fetchWidth (address b.entry 364) 364,[]⟩]

theorem aboveScope (e : Loaded l a) : Scoped .linuxRV a.b (aboveLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 364)
    (by change 364 + _ ≤ 752;have := (fw 364).2;omega) (fw 364).1 noAccess) ?_
  exact .empty

theorem above (e : Loaded l a) (h : Cursor l a q m v s 364 (i+1))
    (data : PairData a.b m i row) (upper : HasWord s 30 (wordAt m (pair a.b i+8))) :
    ∃ t, Path engine .linuxRV a.b (aboveLog a.b) s t ∧
      Cursor l a q m v t (if row.largest < v.pn.toNat then 340 else 368) (i+1) := by
  have act := h.active
  let u0 := s
  have br := one_bltu e act.atSite (lhs := 30) (rhs := 6)
    (target := 340) (by decide +kernel)
    (inst364 u0 (e.controls _ act.atSite.frame).2.2)
    (-24) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    upper h.pn rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [data.high,decide_eq_true_eq] at br
  by_cases take : row.largest < v.pn.toNat
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 364 u0 (address l.actualEntry 340)
    have run := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 364,
      fetchWidth (address l.actualEntry 364) 364,[]⟩] u0 t at run
    rw [← e.located.entry] at run
    refine ⟨t,run,⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.mem,?_,?_,?_,?_,?_,?_,?_⟩⟩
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
    let t := skipStep l.actualEntry 364 u0
    have run := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 364,
      fetchWidth (address l.actualEntry 364) 364,[]⟩] u0 t at run
    rw [← e.located.entry] at run
    refine ⟨t,run,⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.mem,?_,?_,?_,?_,?_,?_,?_⟩⟩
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
