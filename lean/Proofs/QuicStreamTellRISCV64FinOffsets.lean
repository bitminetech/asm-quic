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

def finOffsetsLog (b : Buffers) : List Event :=
  [⟨address b.entry 438,fetchWidth (address b.entry 438) 438,[(.read,b.stream+328,8)]⟩,
   ⟨address b.entry 442,fetchWidth (address b.entry 442) 442,[(.read,b.stream+312,8)]⟩,
   ⟨address b.entry 446,fetchWidth (address b.entry 446) 446,[]⟩]

theorem finOffsetsScope (e : Loaded l a) : Scoped .linuxRV a.b (finOffsetsLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 438)
    (by change 438 + _ ≤ 900;have := (fw 438).2;omega) (fw 438).1 (singleAccess
      (x := (.read,a.b.stream+328,8)) (show reads .linuxRV a.b (a.b.stream+328) 8 from .inl (g.streamRead (d := 328) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 442)
    (by change 442 + _ ≤ 900;have := (fw 442).2;omega) (fw 442).1 (singleAccess
      (x := (.read,a.b.stream+312,8)) (show reads .linuxRV a.b (a.b.stream+312) 8 from .inl (g.streamRead (d := 312) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 446)
    (by change 446 + _ ≤ 900;have := (fw 446).2;omega) (fw 446).1 noAccess) ?_
  exact .empty

theorem finOffsets (e : Loaded l a) (act : Active l a s 438)
    (src0 : wordAt (bytes a s) (a.b.stream+328) = w)
    (src1 : wordAt (bytes a s) (a.b.stream+312) = v) :
    ∃ t, Path engine .linuxRV a.b (finOffsetsLog a.b) s t ∧
      (bytes a t) = (bytes a s) ∧
      Active l a t (if w = v then 450 else 526) := by
  have g := e.geometry
  let u0 := s
  have rd328 := g.streamRead (d := 328) (n := 8) (by decide) (by decide)
  have rd312 := g.streamRead (d := 312) (n := 8) (by decide) (by decide)
  have p0 : At (a := a) l u0 438 := act.atSite
  have addr0 : u0.regs.get? .x18 = some (a.b.stream) := act.stream
  have place0 : reg u0 .x18 = a.b.stream := by simp [reg,addr0]
  have fit0 : (a.b.stream+328).toNat+8 ≤ 2^64 := subvalid g.state rd328
  have val0 : mappedBytes (mapping a u0) (a.b.stream+328) 8 = w :=
    (mappedWord (a := a) (s := u0) fit0 rfl).trans src0
  have align0 := g.streamAligned (d := 328) (by decide) (by decide)
  have read0 : canRead a.b (a.b.stream+328) 8 := ⟨by decide,align0,.inl rd328⟩
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 18) (dst := 6) (by decide +kernel)
    (inst438 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ act.stream 328 rfl
    (a.b.stream+328) rfl read0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 438 u0 6 (w)
  change At (a := a) l u1 442 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 438,
    fetchWidth (address l.actualEntry 438) 438,[(.read,reg u0 .x18+328,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,place0] at r0
  have h1 : HasWord u1 6 (w) := word_set (validReg _ (by decide)) _
  have addr1 : u1.regs.get? .x18 = some (a.b.stream) := (act.stream.regKeep (dst := 6) (by decide))
  have place1 : reg u1 .x18 = a.b.stream := by simp [reg,addr1]
  have fit1 : (a.b.stream+312).toNat+8 ≤ 2^64 := subvalid g.state rd312
  have val1 : mappedBytes (mapping a u1) (a.b.stream+312) 8 = v :=
    (mappedWord (a := a) (s := u1) fit1 rfl).trans src1
  have align1 := g.streamAligned (d := 312) (by decide) (by decide)
  have read1 : canRead a.b (a.b.stream+312) 8 := ⟨by decide,align1,.inl rd312⟩
  obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 18) (dst := 7) (by decide +kernel)
    (inst442 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (act.stream.regKeep (dst := 6) (by decide)) 312 rfl
    (a.b.stream+312) rfl read1 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val1] at mv1 p2
  let u2 := regStep l.actualEntry 442 u1 7 (v)
  change At (a := a) l u2 446 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 442,
    fetchWidth (address l.actualEntry 442) 442,[(.read,reg u1 .x18+312,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,place1] at r1
  have h2 : HasWord u2 7 (v) := word_set (validReg _ (by decide)) _
  have branch := one_branch e p2 (lhs := 6) (rhs := 7) (target := 526) (by decide +kernel)
    (inst446 u2 (e.controls _ p2.frame).2.2) .ne 80 w v
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (h1.regKeep (by decide)) h2 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at branch
  by_cases h : w = v
  · rw [if_pos h]
    simp only [if_neg (show ¬(w ≠ v) from fun f => f h)] at branch
    obtain ⟨mv2,p3⟩ := branch
    let u3 := skipStep l.actualEntry 446 u2
    have r2 := mv2.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 446,
      fetchWidth (address l.actualEntry 446) 446,[]⟩] u2 u3 at r2
    rw [← e.located.entry] at r2
    refine ⟨u3,r0.append (r1.append (r2)),rfl,
      ⟨p3,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals
      apply skip_keeps _ (by decide) (by decide)
      repeat (apply HasWord.regKeep _ (by decide))
      first | exact act.sp | exact act.arena | exact act.actions | exact act.stream | exact act.connection | exact act.freed | assumption
  · rw [if_neg h]
    simp only [if_pos h] at branch
    obtain ⟨mv2,p3⟩ := branch
    let u3 := jumpStep l.actualEntry 446 u2 (address l.actualEntry 526)
    have r2 := mv2.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 446,
      fetchWidth (address l.actualEntry 446) 446,[]⟩] u2 u3 at r2
    rw [← e.located.entry] at r2
    refine ⟨u3,r0.append (r1.append (r2)),rfl,
      ⟨p3,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals
      apply jump_keeps _ (by decide) (by decide)
      repeat (apply HasWord.regKeep _ (by decide))
      first | exact act.sp | exact act.arena | exact act.actions | exact act.stream | exact act.connection | exact act.freed | assumption

end Quic.StreamTell.RISCV64
