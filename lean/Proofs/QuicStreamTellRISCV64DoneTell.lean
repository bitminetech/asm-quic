import Proofs.QuicStreamTellRISCV64GuardSites
import Proofs.QuicStreamTellRISCV64Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : RAMMachine} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load .linuxRV} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children RAMMachine}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

variable {w v : Address}

def doneTellLog (b : Buffers) : List Event :=
  [⟨address b.entry 750,fetchWidth (address b.entry 750) 750,[]⟩,
   ⟨address b.entry 752,fetchWidth (address b.entry 752) 752,[]⟩,
   ⟨address b.entry 754,fetchWidth (address b.entry 754) 754,[]⟩,
   ⟨address b.entry 758,fetchWidth (address b.entry 758) 758,[]⟩]

theorem doneTellScope (e : Loaded l a) : Scoped .linuxRV a.b (doneTellLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 750)
    (by change 750 + _ ≤ 900;have := (fw 750).2;omega) (fw 750).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 752)
    (by change 752 + _ ≤ 900;have := (fw 752).2;omega) (fw 752).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 754)
    (by change 754 + _ ≤ 900;have := (fw 754).2;omega) (fw 754).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 758)
    (by change 758 + _ ≤ 900;have := (fw 758).2;omega) (fw 758).1 noAccess) ?_
  exact .empty

theorem doneTell (e : Loaded l a) (act : Active l a s 750)
    (flag : HasWord s 5 w) :
    ∃ t, Path engine .linuxRV a.b (doneTellLog a.b) s t ∧
      (bytes a t) = (bytes a s) ∧
      Active l a t (if (w &&& 24576) = 0 then 862 else 762) ∧ HasWord t 5 w := by
  have g := e.geometry
  let u0 := s
  have p0 : At (a := a) l u0 750 := act.atSite
  obtain ⟨mv0,p1⟩ := one_add e p0 (lhs := 0) (rhs := 5) (dst := 6) (by decide +kernel)
    (inst750 u0 (e.controls _ p0.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl flag rfl
  rw [show (0 : Address) + w = w by simp] at mv0 p1
  let u1 := regStep l.actualEntry 750 u0 6 (w)
  change At (a := a) l u1 752 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 750,
    fetchWidth (address l.actualEntry 750) 750,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 6 (w) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := high752 e p1
  let u2 := regStep l.actualEntry 752 u1 31 24576
  change At (a := a) l u2 754 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 752,
    fetchWidth (address l.actualEntry 752) 752,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 31 24576 := word_set (validReg _ (by decide)) _
  obtain ⟨mv2,p3⟩ := one_and e p2 (lhs := 6) (rhs := 31) (dst := 6) (by decide +kernel)
    (inst754 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (h1.regKeep (dst := 31) (by decide)) h2 rfl
  let u3 := regStep l.actualEntry 754 u2 6 ((w &&& 24576))
  change At (a := a) l u3 758 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 754,
    fetchWidth (address l.actualEntry 754) 754,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 6 ((w &&& 24576)) := word_set (validReg _ (by decide)) _
  have branch := one_branch e p3 (lhs := 6) (rhs := 0) (target := 862) (by decide +kernel)
    (inst758 u3 (e.controls _ p3.frame).2.2) .eq 104 (w &&& 24576) 0
    (.inr (validReg _ (by decide))) (.inl rfl)
    h3 rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at branch
  by_cases h : (w &&& 24576) = 0
  · rw [if_pos h]
    simp only [if_pos h] at branch
    obtain ⟨mv3,p4⟩ := branch
    let u4 := jumpStep l.actualEntry 758 u3 (address l.actualEntry 862)
    have r3 := mv3.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 758,
      fetchWidth (address l.actualEntry 758) 758,[]⟩] u3 u4 at r3
    rw [← e.located.entry] at r3
    refine ⟨u4,r0.append (r1.append (r2.append (r3))),rfl,
      ⟨p4,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals
      apply jump_keeps _ (by decide) (by decide)
      repeat (apply HasWord.regKeep _ (by decide))
      first | exact act.sp | exact act.arena | exact act.actions | exact act.stream | exact act.connection | exact act.freed | assumption
  · rw [if_neg h]
    simp only [if_neg h] at branch
    obtain ⟨mv3,p4⟩ := branch
    let u4 := skipStep l.actualEntry 758 u3
    have r3 := mv3.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 758,
      fetchWidth (address l.actualEntry 758) 758,[]⟩] u3 u4 at r3
    rw [← e.located.entry] at r3
    refine ⟨u4,r0.append (r1.append (r2.append (r3))),rfl,
      ⟨p4,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals
      apply skip_keeps _ (by decide) (by decide)
      repeat (apply HasWord.regKeep _ (by decide))
      first | exact act.sp | exact act.arena | exact act.actions | exact act.stream | exact act.connection | exact act.freed | assumption

end Quic.StreamTell.RISCV64
