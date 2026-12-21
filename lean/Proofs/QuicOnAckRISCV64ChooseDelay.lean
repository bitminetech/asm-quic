import Proofs.QuicOnAckRISCV64PlaceLatest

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

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

def delayBranchLog (b : Buffers) : List Event :=
  [⟨address b.entry 492,fetchWidth (address b.entry 492) 492,[]⟩,
   ⟨address b.entry 494,fetchWidth (address b.entry 494) 494,[]⟩,
   ⟨address b.entry 496,fetchWidth (address b.entry 496) 496,[]⟩]

theorem delayBranchScope (e : Loaded l a) : Scoped .linuxRV a.b (delayBranchLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 492)
    (by change 492 + _ ≤ 752;have := (fw 492).2;omega) (fw 492).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 494)
    (by change 494 + _ ≤ 752;have := (fw 494).2;omega) (fw 494).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 496)
    (by change 496 + _ ≤ 752;have := (fw 496).2;omega) (fw 496).1 noAccess) ?_
  exact .empty

def includeDelayLog (b : Buffers) : List Event :=
  [⟨address b.entry 500,fetchWidth (address b.entry 500) 500,[]⟩]

theorem includeDelayScope (e : Loaded l a) : Scoped .linuxRV a.b (includeDelayLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 500)
    (by change 500 + _ ≤ 752;have := (fw 500).2;omega) (fw 500).1 noAccess) ?_
  exact .empty


theorem delayBranch (e : Loaded l a) (h : Sampled l a q k m u z v s 492) :
    ∃ t, Path engine .linuxRV a.b (delayBranchLog a.b) s t ∧
      Sampled l a q k m u z v t (if q.space ≠ 2 then 502 else 500) ∧ HasWord t 5 0 := by
  have act := h.active
  let u0 := s
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_addi e (off := 492) p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst492 u0 (e.controls _ p0.frame).2.1)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u1 := regStep l.actualEntry 492 u0 5 (0)
  change At (a := a) l u1 494 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 492,
    fetchWidth (address l.actualEntry 492) 492,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 5 (0) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_addi e (off := 494) p1 (src := 0) (dst := 7) (by decide +kernel)
    (inst494 u1 (e.controls _ p1.frame).2.1)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 2 rfl
  let u2 := regStep l.actualEntry 494 u1 7 (2)
  change At (a := a) l u2 496 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 494,
    fetchWidth (address l.actualEntry 494) 494,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 7 (2) := word_set (validReg _ (by decide)) _
  have space : HasWord u2 18 q.space := (act.space.regKeep (by decide)).regKeep (by decide)
  have zero : HasWord u2 5 0 := h1.regKeep (by decide)
  have br := one_branch e p2 (lhs := 18) (rhs := 7) (target := 502) (by decide +kernel)
    (inst496 u2 (e.controls _ p2.frame).2.2)
    .ne (6) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    space h2 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : q.space ≠ 2
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 496 u2 (address l.actualEntry 502)
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 496,
      fetchWidth (address l.actualEntry 496) 496,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append r2),⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_⟩,jump_keeps zero (by decide) (by decide)⟩
    all_goals apply jump_keeps _ (by decide) (by decide)
    all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.batch
    · exact h.selected
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 496 u2
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 496,
      fetchWidth (address l.actualEntry 496) 496,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append r2),⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_⟩,skip_keeps zero (by decide) (by decide)⟩
    all_goals apply skip_keeps _ (by decide) (by decide)
    all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.batch
    · exact h.selected

theorem includeDelay (e : Loaded l a) (h : Sampled l a q k m u z v s 500) :
    ∃ t, Path engine .linuxRV a.b (includeDelayLog a.b) s t ∧
      Sampled l a q k m u z v t 502 ∧ HasWord t 5 q.delay := by
  have act := h.active
  let u0 := s
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_add e p0 (lhs := 0) (rhs := 21) (dst := 5) (by decide +kernel)
    (inst500 u0 (e.controls _ p0.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl act.delay rfl
  rw [show (0 : Address)+q.delay = q.delay by simp] at mv0 p1
  let u1 := regStep l.actualEntry 500 u0 5 (q.delay)
  change At (a := a) l u1 502 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 500,
    fetchWidth (address l.actualEntry 500) 500,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 5 (q.delay) := word_set (validReg _ (by decide)) _
  refine ⟨u1,r0,⟨⟨p1,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_⟩,h1⟩
  all_goals iterate 1 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact h.batch
  · exact h.selected

def delayLog (a : Invocation) (q : Request) :=
  delayBranchLog a.b ++ if q.space ≠ 2 then [] else includeDelayLog a.b

theorem chooseDelay (e : Loaded l a) (h : Sampled l a q k m u z v s 492) :
    ∃ t, Path engine .linuxRV a.b (delayLog a q) s t ∧
      Sampled l a q k m u z v t 502 ∧ HasWord t 5 (ackDelay q) := by
  obtain ⟨t,run,ready,zero⟩ := delayBranch e h
  unfold delayLog ackDelay
  by_cases key : q.space ≠ 2
  · rw [if_pos key] at ready
    rw [if_pos key,if_pos key,List.append_nil]
    exact ⟨t,run,ready,zero⟩
  rw [if_neg key] at ready
  rw [if_neg key,if_neg key]
  obtain ⟨w,read,done⟩ := includeDelay e ready
  exact ⟨w,run.append read,done⟩

theorem delayScope (e : Loaded l a) (q : Request) : Scoped .linuxRV a.b (delayLog a q) := by
  apply Scoped.append (delayBranchScope e)
  split
  · exact .empty
  · exact includeDelayScope e

end Quic.OnAck.RISCV64
