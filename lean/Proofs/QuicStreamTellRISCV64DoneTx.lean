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

def doneTxLog (b : Buffers) : List Event :=
  [⟨address b.entry 730,fetchWidth (address b.entry 730) 730,[(.read,b.stream+48,8)]⟩,
   ⟨address b.entry 734,fetchWidth (address b.entry 734) 734,[]⟩,
   ⟨address b.entry 738,fetchWidth (address b.entry 738) 738,[]⟩]

theorem doneTxScope (e : Loaded l a) : Scoped .linuxRV a.b (doneTxLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 730)
    (by change 730 + _ ≤ 900;have := (fw 730).2;omega) (fw 730).1 (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads .linuxRV a.b (a.b.stream+48) 8 from .inl (g.streamRead (d := 48) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 734)
    (by change 734 + _ ≤ 900;have := (fw 734).2;omega) (fw 734).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 738)
    (by change 738 + _ ≤ 900;have := (fw 738).2;omega) (fw 738).1 noAccess) ?_
  exact .empty

theorem doneTx (e : Loaded l a) (act : Active l a s 730)
    (src0 : wordAt (bytes a s) (a.b.stream+48) = w) :
    ∃ t, Path engine .linuxRV a.b (doneTxLog a.b) s t ∧
      (bytes a t) = (bytes a s) ∧
      Active l a t (if (w &&& 64) = 0 then 862 else 742) ∧ HasWord t 5 w := by
  have g := e.geometry
  let u0 := s
  have rd48 := g.streamRead (d := 48) (n := 8) (by decide) (by decide)
  have p0 : At (a := a) l u0 730 := act.atSite
  have addr0 : u0.regs.get? .x18 = some (a.b.stream) := act.stream
  have place0 : reg u0 .x18 = a.b.stream := by simp [reg,addr0]
  have fit0 : (a.b.stream+48).toNat+8 ≤ 2^64 := subvalid g.state rd48
  have val0 : mappedBytes (mapping a u0) (a.b.stream+48) 8 = w :=
    (mappedWord (a := a) (s := u0) fit0 rfl).trans src0
  have align0 := g.streamAligned (d := 48) (by decide) (by decide)
  have read0 : canRead a.b (a.b.stream+48) 8 := ⟨by decide,align0,.inl rd48⟩
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 18) (dst := 5) (by decide +kernel)
    (inst730 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ act.stream 48 rfl
    (a.b.stream+48) rfl read0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 730 u0 5 (w)
  change At (a := a) l u1 734 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 730,
    fetchWidth (address l.actualEntry 730) 730,[(.read,reg u0 .x18+48,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,place0] at r0
  have h1 : HasWord u1 5 (w) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_andi e (off := 734) p1 (src := 5) (dst := 6) (by decide +kernel)
    (inst734 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h1 64 rfl
  let u2 := regStep l.actualEntry 734 u1 6 ((w &&& 64))
  change At (a := a) l u2 738 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 734,
    fetchWidth (address l.actualEntry 734) 734,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 6 ((w &&& 64)) := word_set (validReg _ (by decide)) _
  have branch := one_branch e p2 (lhs := 6) (rhs := 0) (target := 862) (by decide +kernel)
    (inst738 u2 (e.controls _ p2.frame).2.2) .eq 124 (w &&& 64) 0
    (.inr (validReg _ (by decide))) (.inl rfl)
    h2 rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at branch
  by_cases h : (w &&& 64) = 0
  · rw [if_pos h]
    simp only [if_pos h] at branch
    obtain ⟨mv2,p3⟩ := branch
    let u3 := jumpStep l.actualEntry 738 u2 (address l.actualEntry 862)
    have r2 := mv2.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 738,
      fetchWidth (address l.actualEntry 738) 738,[]⟩] u2 u3 at r2
    rw [← e.located.entry] at r2
    refine ⟨u3,r0.append (r1.append (r2)),rfl,
      ⟨p3,?_,?_,?_,?_,?_,?_⟩,jump_keeps (h1.regKeep (by decide)) (by decide) (by decide)⟩
    all_goals
      apply jump_keeps _ (by decide) (by decide)
      iterate 2 (apply HasWord.regKeep _ (by decide))
      first | exact act.sp | exact act.arena | exact act.actions | exact act.stream | exact act.connection | exact act.freed | assumption
  · rw [if_neg h]
    simp only [if_neg h] at branch
    obtain ⟨mv2,p3⟩ := branch
    let u3 := skipStep l.actualEntry 738 u2
    have r2 := mv2.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 738,
      fetchWidth (address l.actualEntry 738) 738,[]⟩] u2 u3 at r2
    rw [← e.located.entry] at r2
    refine ⟨u3,r0.append (r1.append (r2)),rfl,
      ⟨p3,?_,?_,?_,?_,?_,?_⟩,skip_keeps (h1.regKeep (by decide)) (by decide) (by decide)⟩
    all_goals
      apply skip_keeps _ (by decide) (by decide)
      iterate 2 (apply HasWord.regKeep _ (by decide))
      first | exact act.sp | exact act.arena | exact act.actions | exact act.stream | exact act.connection | exact act.freed | assumption

end Quic.StreamTell.RISCV64
