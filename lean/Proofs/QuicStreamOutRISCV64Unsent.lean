import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64LimitSites

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


open Quic.HeapFree.RISCV64 (Condition)
variable {tag : Address} {ans : StreamFrame.Result}

def HasNat (s : RAMMachine) (k n : Nat) := ∃ w, HasWord s k w ∧ w.toNat = n

structure CreditAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (q : Quic.StreamOut.State)
    (pc amount : Nat) : Prop where
  active : Active l a s pc q.wire.length
  sent : HasNat s 6 q.sent
  last : HasNat s 7 a.b.q.queue.written
  bytesLeft : HasNat s 12 amount

def unsentLog (b : Buffers) : List Event :=
  [⟨address b.entry 772,fetchWidth (address b.entry 772) 772,[(.read,b.stream+104,8)]⟩,
   ⟨address b.entry 776,fetchWidth (address b.entry 776) 776,[(.read,b.stream+96,8)]⟩,
   ⟨address b.entry 780,fetchWidth (address b.entry 780) 780,[]⟩]

theorem unsentScope (e : Loaded l a) : Scoped .linuxRV a.b (unsentLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 772)
    (by change 772 + _ ≤ 1040;have := (fw 772).2;omega) (fw 772).1 (singleAccess
      (x := (.read,a.b.stream+104,8)) (show reads .linuxRV a.b (a.b.stream+104) 8 from
        .inl (g.streamRead (i := 104) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 776)
    (by change 776 + _ ≤ 1040;have := (fw 776).2;omega) (fw 776).1 (singleAccess
      (x := (.read,a.b.stream+96,8)) (show reads .linuxRV a.b (a.b.stream+96) 8 from
        .inl (g.streamRead (i := 96) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 780)
    (by change 780 + _ ≤ 1040;have := (fw 780).2;omega) (fw 780).1 noAccess) ?_
  exact .empty


theorem unsent (e : Loaded l a) (src : DataAt l a s 772 q) (prior : Prior a.b.q q) :
    ∃ t, Path engine .linuxRV a.b (unsentLog a.b) s t ∧ t.mem = s.mem ∧
      CreditAt l a t q 784 (a.b.q.queue.written - q.sent) := by
  have h := src.1
  have data := src.words e
  have g := e.geometry
  obtain ⟨r0,p1⟩ := one_load8 e h.atSite (src := 18) (dst := 6) (by decide +kernel)
    (inst772 s (e.controls _ h.atSite.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.stream 104 rfl (a.b.stream+104) rfl
    ⟨by decide,g.streamAligned (i := 104) (by decide) (by decide),.inl (g.streamRead (i := 104) (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let x := mappedBytes (mapping a s) (a.b.stream+104) 8
  let u := regStep l.actualEntry 772 s 6 x
  change At (a := a) l u 776 at p1
  have h1 : Active l a u 776 q.wire.length := h.regNext p1 (by decide)
  have val : HasWord u 6 x := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_load8 e p1 (src := 18) (dst := 7) (by decide +kernel)
    (inst776 u (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h1.stream 96 rfl (a.b.stream+96) rfl
    ⟨by decide,g.streamAligned (i := 96) (by decide) (by decide),.inl (g.streamRead (i := 96) (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let y := mappedBytes (mapping a u) (a.b.stream+96) 8
  let v := regStep l.actualEntry 776 u 7 y
  change At (a := a) l v 780 at p2
  have h2 : Active l a v 780 q.wire.length := h1.regNext p2 (by decide)
  have left : HasWord v 6 x := val.regKeep (by decide)
  have right : HasWord v 7 y := word_set (validReg _ (by decide)) _
  have last : y.toNat = a.b.q.queue.written := data.written
  have sent : x.toNat = q.sent := data.sent
  obtain ⟨r2,p3⟩ := one_sub e p2 (lhs := 7) (rhs := 6) (dst := 12) (by decide +kernel)
    (inst780 v (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ right left rfl
  let t := regStep l.actualEntry 780 v 12 (y-x)
  have first := r0.path
  have second := r1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 772,fetchWidth (address l.actualEntry 772) 772,
    [(.read,reg s .x18+104,8)]⟩] s u at first
  change Path engine .linuxRV a.b [⟨address l.actualEntry 776,fetchWidth (address l.actualEntry 776) 776,
    [(.read,reg u .x18+96,8)]⟩] u v at second
  have base {t : RAMMachine} (st : HasWord t 18 a.b.stream) : reg t .x18 = a.b.stream := by
    change t.regs.get? .x18 = some a.b.stream at st
    simp [reg,st]
  rw [base h.stream] at first
  rw [base h1.stream] at second
  rw [unsentLog,e.located.entry]
  exact ⟨t,first.append (second.append r2.path),rfl,h2.regNext p3 (by decide),
    ⟨x,left.regKeep (by decide),sent⟩,⟨y,right.regKeep (by decide),last⟩,
    ⟨y-x,word_set (validReg _ (by decide)) _,wordSub last sent (initialCredit g prior).1⟩⟩

end Quic.StreamOut.RISCV64
