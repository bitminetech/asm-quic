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

def doneRxLog (b : Buffers) : List Event :=
  [⟨address b.entry 742,fetchWidth (address b.entry 742) 742,[]⟩,
   ⟨address b.entry 746,fetchWidth (address b.entry 746) 746,[]⟩]

theorem doneRxScope (e : Loaded l a) : Scoped .linuxRV a.b (doneRxLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 742)
    (by change 742 + _ ≤ 900;have := (fw 742).2;omega) (fw 742).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 746)
    (by change 746 + _ ≤ 900;have := (fw 746).2;omega) (fw 746).1 noAccess) ?_
  exact .empty

theorem doneRx (e : Loaded l a) (act : Active l a s 742)
    (flag : HasWord s 5 w) :
    ∃ t, Path engine .linuxRV a.b (doneRxLog a.b) s t ∧
      (bytes a t) = (bytes a s) ∧
      Active l a t (if (w &&& 256) = 0 then 862 else 750) ∧ HasWord t 5 w := by
  have g := e.geometry
  let u0 := s
  have p0 : At (a := a) l u0 742 := act.atSite
  obtain ⟨mv0,p1⟩ := one_andi e (off := 742) p0 (src := 5) (dst := 6) (by decide +kernel)
    (inst742 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ flag 256 rfl
  let u1 := regStep l.actualEntry 742 u0 6 ((w &&& 256))
  change At (a := a) l u1 746 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 742,
    fetchWidth (address l.actualEntry 742) 742,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 6 ((w &&& 256)) := word_set (validReg _ (by decide)) _
  have branch := one_branch e p1 (lhs := 6) (rhs := 0) (target := 862) (by decide +kernel)
    (inst746 u1 (e.controls _ p1.frame).2.2) .eq 116 (w &&& 256) 0
    (.inr (validReg _ (by decide))) (.inl rfl)
    h1 rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at branch
  by_cases h : (w &&& 256) = 0
  · rw [if_pos h]
    simp only [if_pos h] at branch
    obtain ⟨mv1,p2⟩ := branch
    let u2 := jumpStep l.actualEntry 746 u1 (address l.actualEntry 862)
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 746,
      fetchWidth (address l.actualEntry 746) 746,[]⟩] u1 u2 at r1
    rw [← e.located.entry] at r1
    refine ⟨u2,r0.append (r1),rfl,
      ⟨p2,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals
      apply jump_keeps _ (by decide) (by decide)
      repeat (apply HasWord.regKeep _ (by decide))
      first | exact act.sp | exact act.arena | exact act.actions | exact act.stream | exact act.connection | exact act.freed | assumption
  · rw [if_neg h]
    simp only [if_neg h] at branch
    obtain ⟨mv1,p2⟩ := branch
    let u2 := skipStep l.actualEntry 746 u1
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 746,
      fetchWidth (address l.actualEntry 746) 746,[]⟩] u1 u2 at r1
    rw [← e.located.entry] at r1
    refine ⟨u2,r0.append (r1),rfl,
      ⟨p2,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals
      apply skip_keeps _ (by decide) (by decide)
      repeat (apply HasWord.regKeep _ (by decide))
      first | exact act.sp | exact act.arena | exact act.actions | exact act.stream | exact act.connection | exact act.freed | assumption

end Quic.StreamTell.RISCV64
