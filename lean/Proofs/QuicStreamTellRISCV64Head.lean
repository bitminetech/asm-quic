import Proofs.QuicStreamTellRISCV64FrontSites
import Proofs.QuicStreamTellFrontKeep

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

def headLog (b : Buffers) : List Event :=
  [⟨address b.entry 190,fetchWidth (address b.entry 190) 190,[(.read,b.stream+304,8)]⟩,
   ⟨address b.entry 194,fetchWidth (address b.entry 194) 194,[]⟩]

theorem headScope (e : Loaded l a) : Scoped .linuxRV a.b (headLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 190)
    (by change 190 + _ ≤ 900;have := (fw 190).2;omega) (fw 190).1 (singleAccess
      (x := (.read,a.b.stream+304,8)) (show reads .linuxRV a.b (a.b.stream+304) 8 from .inl (g.streamRead (d := 304) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 194)
    (by change 194 + _ ≤ 900;have := (fw 194).2;omega) (fw 194).1 noAccess) ?_
  exact .empty

def finalPC : Nat := 418
def inspectPC : Nat := 198
def headPC (v : Address) := if v = 0 then finalPC else inspectPC
def HeadReg (t : RAMMachine) (v : Address) := HasWord t 19 v

theorem loadHead (e : Loaded l a) {u0 : RAMMachine} {v : Address}
    (act : Active l a u0 receivePC)
    (word : Quic.StreamFree.Registered.wordAt (bytes a u0) (a.b.stream+304) = v) :
    ∃ t, Path engine .linuxRV a.b (headLog a.b) u0 t ∧
      (bytes a t) = (bytes a u0) ∧ Active l a t (headPC v) ∧ HeadReg t v := by
  have g := e.geometry
  have rd := g.streamRead (n := 8) (d := 304) (by decide) (by decide)
  obtain ⟨p0,sp,arena,actions,stream,conn,freed⟩ := act
  have place : reg u0 .x18 = a.b.stream := by
    change u0.regs.get? .x18 = some a.b.stream at stream
    simp [reg,stream]
  have access : canRead a.b (a.b.stream+304) 8 :=
    ⟨by decide,g.streamAligned (d := 304) (by decide) (by decide),.inl rd⟩
  have val : mappedBytes (mapping a u0) (a.b.stream+304) 8 = v :=
    (mappedWord (subvalid g.state rd) rfl).trans word
  obtain ⟨mv0,p1⟩ := one_load8 e (off := 190) p0 (src := 18) (dst := 19) (by decide +kernel)
    (inst190 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ stream 304 rfl (a.b.stream+304) rfl access
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val] at mv0 p1
  let u1 := regStep l.actualEntry 190 u0 19 v
  change At (a := a) l u1 194 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 190,
    fetchWidth (address l.actualEntry 190) 190,[(.read,reg u0 .x18+304,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,place] at r0
  have h1 : HasWord u1 19 v := word_set (validReg _ (by decide)) _
  have branch := one_branch e p1 (lhs := 19) (rhs := 0) (target := 418) (by decide +kernel)
    (inst194 u1 (e.controls _ p1.frame).2.2)
    .eq 224 _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    h1 rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at branch
  by_cases h : v = 0
  · rw [headPC,if_pos h]
    simp only [if_pos h] at branch
    obtain ⟨mv1,p2⟩ := branch
    let u2 := jumpStep l.actualEntry 194 u1 (address l.actualEntry 418)
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 194,
      fetchWidth (address l.actualEntry 194) 194,[]⟩] u1 u2 at r1
    rw [← e.located.entry] at r1
    refine ⟨u2,r0.append r1,rfl,⟨p2,?_,?_,?_,?_,?_,?_⟩,jump_keeps h1 (by decide) (by decide)⟩
    all_goals
      apply jump_keeps _ (by decide) (by decide)
      apply HasWord.regKeep _ (by decide)
      assumption
  · rw [headPC,if_neg h]
    simp only [if_neg h] at branch
    obtain ⟨mv1,p2⟩ := branch
    let u2 := skipStep l.actualEntry 194 u1
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 194,
      fetchWidth (address l.actualEntry 194) 194,[]⟩] u1 u2 at r1
    rw [← e.located.entry] at r1
    refine ⟨u2,r0.append r1,rfl,⟨p2,?_,?_,?_,?_,?_,?_⟩,skip_keeps h1 (by decide) (by decide)⟩
    all_goals
      apply skip_keeps _ (by decide) (by decide)
      apply HasWord.regKeep _ (by decide)
      assumption

end Quic.StreamTell.RISCV64
