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

def finFlagsLog (b : Buffers) : List Event :=
  [⟨address b.entry 418,fetchWidth (address b.entry 418) 418,[(.read,b.stream+48,8)]⟩,
   ⟨address b.entry 422,fetchWidth (address b.entry 422) 422,[]⟩,
   ⟨address b.entry 424,fetchWidth (address b.entry 424) 424,[]⟩,
   ⟨address b.entry 426,fetchWidth (address b.entry 426) 426,[]⟩,
   ⟨address b.entry 430,fetchWidth (address b.entry 430) 430,[]⟩,
   ⟨address b.entry 434,fetchWidth (address b.entry 434) 434,[]⟩]

theorem finFlagsScope (e : Loaded l a) : Scoped .linuxRV a.b (finFlagsLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 418)
    (by change 418 + _ ≤ 900;have := (fw 418).2;omega) (fw 418).1 (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads .linuxRV a.b (a.b.stream+48) 8 from .inl (g.streamRead (d := 48) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 422)
    (by change 422 + _ ≤ 900;have := (fw 422).2;omega) (fw 422).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 424)
    (by change 424 + _ ≤ 900;have := (fw 424).2;omega) (fw 424).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 426)
    (by change 426 + _ ≤ 900;have := (fw 426).2;omega) (fw 426).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 430)
    (by change 430 + _ ≤ 900;have := (fw 430).2;omega) (fw 430).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 434)
    (by change 434 + _ ≤ 900;have := (fw 434).2;omega) (fw 434).1 noAccess) ?_
  exact .empty

theorem finFlags (e : Loaded l a) (act : Active l a s 418)
    (src0 : wordAt (bytes a s) (a.b.stream+48) = w) :
    ∃ t, Path engine .linuxRV a.b (finFlagsLog a.b) s t ∧
      (bytes a t) = (bytes a s) ∧
      Active l a t (if (w &&& 24832) = 0 then 438 else 526) := by
  have g := e.geometry
  let u0 := s
  have rd48 := g.streamRead (d := 48) (n := 8) (by decide) (by decide)
  have p0 : At (a := a) l u0 418 := act.atSite
  have addr0 : u0.regs.get? .x18 = some (a.b.stream) := act.stream
  have place0 : reg u0 .x18 = a.b.stream := by simp [reg,addr0]
  have fit0 : (a.b.stream+48).toNat+8 ≤ 2^64 := subvalid g.state rd48
  have val0 : mappedBytes (mapping a u0) (a.b.stream+48) 8 = w :=
    (mappedWord (a := a) (s := u0) fit0 rfl).trans src0
  have align0 := g.streamAligned (d := 48) (by decide) (by decide)
  have read0 : canRead a.b (a.b.stream+48) 8 := ⟨by decide,align0,.inl rd48⟩
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 18) (dst := 5) (by decide +kernel)
    (inst418 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ act.stream 48 rfl
    (a.b.stream+48) rfl read0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 418 u0 5 (w)
  change At (a := a) l u1 422 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 418,
    fetchWidth (address l.actualEntry 418) 418,[(.read,reg u0 .x18+48,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,place0] at r0
  have h1 : HasWord u1 5 (w) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 5) (dst := 6) (by decide +kernel)
    (inst422 u1 (e.controls _ p1.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h1 rfl
  rw [show (0 : Address) + w = w by simp] at mv1 p2
  let u2 := regStep l.actualEntry 422 u1 6 (w)
  change At (a := a) l u2 424 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 422,
    fetchWidth (address l.actualEntry 422) 422,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 6 (w) := word_set (validReg _ (by decide)) _
  obtain ⟨mv2,p3⟩ := high424 e p2
  let u3 := regStep l.actualEntry 424 u2 31 24576
  change At (a := a) l u3 426 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 424,
    fetchWidth (address l.actualEntry 424) 424,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 31 24576 := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_addi e (off := 426) p3 (src := 31) (dst := 31) (by decide +kernel)
    (inst426 u3 (e.controls _ p3.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3 256 rfl
  let u4 := regStep l.actualEntry 426 u3 31 (24832)
  change At (a := a) l u4 430 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 426,
    fetchWidth (address l.actualEntry 426) 426,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have h4 : HasWord u4 31 (24832) := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_and e p4 (lhs := 6) (rhs := 31) (dst := 6) (by decide +kernel)
    (inst430 u4 (e.controls _ p4.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ ((h2.regKeep (dst := 31) (by decide)).regKeep (dst := 31) (by decide)) h4 rfl
  let u5 := regStep l.actualEntry 430 u4 6 ((w &&& 24832))
  change At (a := a) l u5 434 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 430,
    fetchWidth (address l.actualEntry 430) 430,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have h5 : HasWord u5 6 ((w &&& 24832)) := word_set (validReg _ (by decide)) _
  have branch := one_branch e p5 (lhs := 6) (rhs := 0) (target := 526) (by decide +kernel)
    (inst434 u5 (e.controls _ p5.frame).2.2) .ne 92 (w &&& 24832) 0
    (.inr (validReg _ (by decide))) (.inl rfl)
    h5 rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at branch
  by_cases h : (w &&& 24832) = 0
  · rw [if_pos h]
    simp only [if_neg (show ¬((w &&& 24832) ≠ 0) from fun f => f h)] at branch
    obtain ⟨mv5,p6⟩ := branch
    let u6 := skipStep l.actualEntry 434 u5
    have r5 := mv5.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 434,
      fetchWidth (address l.actualEntry 434) 434,[]⟩] u5 u6 at r5
    rw [← e.located.entry] at r5
    refine ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),rfl,
      ⟨p6,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals
      apply skip_keeps _ (by decide) (by decide)
      repeat (apply HasWord.regKeep _ (by decide))
      first | exact act.sp | exact act.arena | exact act.actions | exact act.stream | exact act.connection | exact act.freed | assumption
  · rw [if_neg h]
    simp only [if_pos h] at branch
    obtain ⟨mv5,p6⟩ := branch
    let u6 := jumpStep l.actualEntry 434 u5 (address l.actualEntry 526)
    have r5 := mv5.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 434,
      fetchWidth (address l.actualEntry 434) 434,[]⟩] u5 u6 at r5
    rw [← e.located.entry] at r5
    refine ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),rfl,
      ⟨p6,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals
      apply jump_keeps _ (by decide) (by decide)
      repeat (apply HasWord.regKeep _ (by decide))
      first | exact act.sp | exact act.arena | exact act.actions | exact act.stream | exact act.connection | exact act.freed | assumption

end Quic.StreamTell.RISCV64
