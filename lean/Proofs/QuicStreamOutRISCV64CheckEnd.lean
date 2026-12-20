import Proofs.QuicStreamOutLiveWords
import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64RetrySites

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

theorem DataAt.words {i : Nat} (e : Loaded l a) (src : DataAt l a s i q) :
    LiveWords a.b q (fun v => mappedBytes (mapping a s) v 8) := by
  obtain ⟨_,m,bank,data⟩ := src
  have prior : Views (fun v => mappedBytes (mapping a a.initial) v 8) (bytes a a.initial) := fun _ ok => mappedWord ok rfl
  have now : Views (fun v => mappedBytes (mapping a s) v 8) (bytes a s) := fun _ ok => mappedWord ok rfl
  exact data.live e.geometry bank prior now e.fields

def checkEndLog (b : Buffers) : List Event :=
  [⟨address b.entry 738,fetchWidth (address b.entry 738) 738,[(.read,b.stream+104,8)]⟩,
   ⟨address b.entry 742,fetchWidth (address b.entry 742) 742,[(.read,b.stream+96,8)]⟩,
   ⟨address b.entry 746,fetchWidth (address b.entry 746) 746,[]⟩]

theorem checkEndScope (e : Loaded l a) : Scoped .linuxRV a.b (checkEndLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 738)
    (by change 738 + _ ≤ 1040;have := (fw 738).2;omega) (fw 738).1 (singleAccess
      (x := (.read,a.b.stream+104,8)) (show reads .linuxRV a.b (a.b.stream+104) 8 from
        .inl (g.streamRead (i := 104) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 742)
    (by change 742 + _ ≤ 1040;have := (fw 742).2;omega) (fw 742).1 (singleAccess
      (x := (.read,a.b.stream+96,8)) (show reads .linuxRV a.b (a.b.stream+96) 8 from
        .inl (g.streamRead (i := 96) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 746)
    (by change 746 + _ ≤ 1040;have := (fw 746).2;omega) (fw 746).1 noAccess) ?_
  exact .empty


theorem checkEnd (e : Loaded l a) (src : DataAt l a s 738 q) :
    ∃ t, Path engine .linuxRV a.b (checkEndLog a.b) s t ∧
      DataAt l a t (if q.sent < a.b.q.queue.written then 772 else 750) q ∧
      HasWord t 7 (BitVec.ofNat 64 a.b.q.queue.written) := by
  have h := src.1
  have data := src.words e
  have g := e.geometry
  obtain ⟨r0,p1⟩ := one_load8 e h.atSite (src := 18) (dst := 6) (by decide +kernel)
    (inst738 s (e.controls _ h.atSite.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.stream 104 rfl (a.b.stream+104) rfl
    ⟨by decide,g.streamAligned (i := 104) (by decide) (by decide),.inl (g.streamRead (i := 104) (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let x := mappedBytes (mapping a s) (a.b.stream+104) 8
  let u := regStep l.actualEntry 738 s 6 x
  change At (a := a) l u 742 at p1
  have h1 : Active l a u 742 q.wire.length := h.regNext p1 (by decide)
  have val : HasWord u 6 x := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_load8 e p1 (src := 18) (dst := 7) (by decide +kernel)
    (inst742 u (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h1.stream 96 rfl (a.b.stream+96) rfl
    ⟨by decide,g.streamAligned (i := 96) (by decide) (by decide),.inl (g.streamRead (i := 96) (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let y := mappedBytes (mapping a u) (a.b.stream+96) 8
  let v := regStep l.actualEntry 742 u 7 y
  change At (a := a) l v 746 at p2
  have h2 : Active l a v 746 q.wire.length := h1.regNext p2 (by decide)
  have left : HasWord v 6 x := val.regKeep (by decide)
  have right : HasWord v 7 y := word_set (validReg _ (by decide)) _
  have last : y.toNat = a.b.q.queue.written := data.written
  have sent : x.toNat = q.sent := data.sent
  have arg : HasWord v 7 (BitVec.ofNat 64 a.b.q.queue.written) := by
    rw [← wordFromNat last];exact right
  have branch := one_bltu e p2 (lhs := 6) (rhs := 7) (target := 772) (by decide +kernel)
    (inst746 v (e.controls _ p2.frame).2.2) 26 x y
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) left right rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have first := r0.path
  have second := r1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 738,fetchWidth (address l.actualEntry 738) 738,
    [(.read,reg s .x18+104,8)]⟩] s u at first
  change Path engine .linuxRV a.b [⟨address l.actualEntry 742,fetchWidth (address l.actualEntry 742) 742,
    [(.read,reg u .x18+96,8)]⟩] u v at second
  have base {t : RAMMachine} (st : HasWord t 18 a.b.stream) : reg t .x18 = a.b.stream := by
    change t.regs.get? .x18 = some a.b.stream at st
    simp [reg,st]
  rw [base h.stream] at first
  rw [base h1.stream] at second
  rw [checkEndLog,e.located.entry]
  by_cases lt : q.sent < a.b.q.queue.written
  · simp only [sent,last,decide_eq_true_eq,if_pos lt] at branch ⊢
    exact ⟨_,first.append (second.append branch.1.path),src.step (h2.jumpNext branch.2) rfl,
      jump_keeps arg (by decide) (by decide)⟩
  · simp only [sent,last,decide_eq_true_eq,if_neg lt] at branch ⊢
    exact ⟨_,first.append (second.append branch.1.path),src.step (h2.skipNext branch.2) rfl,
      skip_keeps arg (by decide) (by decide)⟩

end Quic.StreamOut.RISCV64
