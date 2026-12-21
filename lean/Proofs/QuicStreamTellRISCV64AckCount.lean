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

def ackCountLog (b : Buffers) : List Event :=
  [⟨address b.entry 626,fetchWidth (address b.entry 626) 626,[(.read,b.stream+112,8)]⟩,
   ⟨address b.entry 630,fetchWidth (address b.entry 630) 630,[(.read,b.stream+344,8)]⟩,
   ⟨address b.entry 634,fetchWidth (address b.entry 634) 634,[]⟩]

theorem ackCountScope (e : Loaded l a) : Scoped .linuxRV a.b (ackCountLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 626)
    (by change 626 + _ ≤ 900;have := (fw 626).2;omega) (fw 626).1 (singleAccess
      (x := (.read,a.b.stream+112,8)) (show reads .linuxRV a.b (a.b.stream+112) 8 from .inl (g.streamRead (d := 112) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 630)
    (by change 630 + _ ≤ 900;have := (fw 630).2;omega) (fw 630).1 (singleAccess
      (x := (.read,a.b.stream+344,8)) (show reads .linuxRV a.b (a.b.stream+344) 8 from .inl (g.streamRead (d := 344) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 634)
    (by change 634 + _ ≤ 900;have := (fw 634).2;omega) (fw 634).1 noAccess) ?_
  exact .empty

theorem ackCount (e : Loaded l a) (act : Active l a s 626)
    (src0 : wordAt (bytes a s) (a.b.stream+112) = w)
    (src1 : wordAt (bytes a s) (a.b.stream+344) = v) :
    ∃ t, Path engine .linuxRV a.b (ackCountLog a.b) s t ∧
      (bytes a t) = (bytes a s) ∧
      Active l a t (if w = v then 718 else 638) := by
  have g := e.geometry
  let u0 := s
  have rd112 := g.streamRead (d := 112) (n := 8) (by decide) (by decide)
  have rd344 := g.streamRead (d := 344) (n := 8) (by decide) (by decide)
  have p0 : At (a := a) l u0 626 := act.atSite
  have addr0 : u0.regs.get? .x18 = some (a.b.stream) := act.stream
  have place0 : reg u0 .x18 = a.b.stream := by simp [reg,addr0]
  have fit0 : (a.b.stream+112).toNat+8 ≤ 2^64 := subvalid g.state rd112
  have val0 : mappedBytes (mapping a u0) (a.b.stream+112) 8 = w :=
    (mappedWord (a := a) (s := u0) fit0 rfl).trans src0
  have align0 := g.streamAligned (d := 112) (by decide) (by decide)
  have read0 : canRead a.b (a.b.stream+112) 8 := ⟨by decide,align0,.inl rd112⟩
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 18) (dst := 5) (by decide +kernel)
    (inst626 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ act.stream 112 rfl
    (a.b.stream+112) rfl read0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 626 u0 5 (w)
  change At (a := a) l u1 630 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 626,
    fetchWidth (address l.actualEntry 626) 626,[(.read,reg u0 .x18+112,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,place0] at r0
  have h1 : HasWord u1 5 (w) := word_set (validReg _ (by decide)) _
  have addr1 : u1.regs.get? .x18 = some (a.b.stream) := (act.stream.regKeep (dst := 5) (by decide))
  have place1 : reg u1 .x18 = a.b.stream := by simp [reg,addr1]
  have fit1 : (a.b.stream+344).toNat+8 ≤ 2^64 := subvalid g.state rd344
  have val1 : mappedBytes (mapping a u1) (a.b.stream+344) 8 = v :=
    (mappedWord (a := a) (s := u1) fit1 rfl).trans src1
  have align1 := g.streamAligned (d := 344) (by decide) (by decide)
  have read1 : canRead a.b (a.b.stream+344) 8 := ⟨by decide,align1,.inl rd344⟩
  obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 18) (dst := 6) (by decide +kernel)
    (inst630 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (act.stream.regKeep (dst := 5) (by decide)) 344 rfl
    (a.b.stream+344) rfl read1 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val1] at mv1 p2
  let u2 := regStep l.actualEntry 630 u1 6 (v)
  change At (a := a) l u2 634 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 630,
    fetchWidth (address l.actualEntry 630) 630,[(.read,reg u1 .x18+344,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,place1] at r1
  have h2 : HasWord u2 6 (v) := word_set (validReg _ (by decide)) _
  have branch := one_branch e p2 (lhs := 5) (rhs := 6) (target := 718) (by decide +kernel)
    (inst634 u2 (e.controls _ p2.frame).2.2) .eq 84 w v
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (h1.regKeep (by decide)) h2 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at branch
  by_cases h : w = v
  · rw [if_pos h]
    simp only [if_pos h] at branch
    obtain ⟨mv2,p3⟩ := branch
    let u3 := jumpStep l.actualEntry 634 u2 (address l.actualEntry 718)
    have r2 := mv2.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 634,
      fetchWidth (address l.actualEntry 634) 634,[]⟩] u2 u3 at r2
    rw [← e.located.entry] at r2
    refine ⟨u3,r0.append (r1.append (r2)),rfl,
      ⟨p3,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals
      apply jump_keeps _ (by decide) (by decide)
      repeat (apply HasWord.regKeep _ (by decide))
      first | exact act.sp | exact act.arena | exact act.actions | exact act.stream | exact act.connection | exact act.freed | assumption
  · rw [if_neg h]
    simp only [if_neg h] at branch
    obtain ⟨mv2,p3⟩ := branch
    let u3 := skipStep l.actualEntry 634 u2
    have r2 := mv2.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 634,
      fetchWidth (address l.actualEntry 634) 634,[]⟩] u2 u3 at r2
    rw [← e.located.entry] at r2
    refine ⟨u3,r0.append (r1.append (r2)),rfl,
      ⟨p3,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals
      apply skip_keeps _ (by decide) (by decide)
      repeat (apply HasWord.regKeep _ (by decide))
      first | exact act.sp | exact act.arena | exact act.actions | exact act.stream | exact act.connection | exact act.freed | assumption

end Quic.StreamTell.RISCV64
