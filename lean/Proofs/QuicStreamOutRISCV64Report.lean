import Proofs.QuicStreamOutReport
import Proofs.QuicStreamOutRISCV64Epilogue
import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64ReportSites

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

theorem savedBounds (a : Invocation) :
    ∀ d v, (d,v) ∈ saved a.initial → d + 8 ≤ frame .linuxRV := by
  intro d v hit
  simp only [saved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
  rcases hit with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide

def reportLog (b : Buffers) : List Event :=
  [⟨address b.entry 998,fetchWidth (address b.entry 998) 998,[]⟩,
   ⟨address b.entry 1002,fetchWidth (address b.entry 1002) 1002,[(.write,b.report,8)]⟩,
   ⟨address b.entry 1006,fetchWidth (address b.entry 1006) 1006,[]⟩]

theorem reportScope (e : Loaded l a) : Scoped .linuxRV a.b (reportLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 998)
    (by change 998 + _ ≤ 1040;have := (fw 998).2;omega) (fw 998).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1002)
    (by change 1002 + _ ≤ 1040;have := (fw 1002).2;omega) (fw 1002).1 (singleAccess (x := (.write,a.b.report,8))
      (reportWrite .linuxRV a.b))) ?_
  refine Scoped.cons (g.observed (d := 1006)
    (by change 1006 + _ ≤ 1040;have := (fw 1006).2;omega) (fw 1006).1 noAccess) ?_
  exact .empty

theorem reportExit {n : Nat} (e : Loaded l a) (c : Children RAMMachine)
    (h : Active l a s 998 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (dataSlots a)) :
    ∃ t, Route engine .linuxRV a.b c ((reportLog a.b).map Observation.step) s t ∧
      Ready l a t ∧ HasWord t 10 0 ∧ bytes a t = reported a.b (bytes a s) n := by
  have g := e.geometry
  have slots : Saved .linuxRV a.b (bytes a s) (saved a.initial) :=
    ⟨bank.value⟩
  have al : a.b.report.toNat % 8 = 0 := g.aligned _ (by simp)
  have grant : canWrite a.b a.b.report 8 := ⟨by decide,al,reportWrite _ _⟩
  obtain ⟨r0,p1⟩ := one_sub e h.atSite (lhs := 19) (rhs := 27) (dst := 5) (by decide +kernel)
    (inst998 s (e.controls _ h.atSite.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h.cursor h.start rfl
  rw [cursorDiff] at r0 p1
  let u := regStep l.actualEntry 998 s 5 (BitVec.ofNat 64 n)
  change At (a := a) l u 1002 at p1
  have ptr : HasWord u 26 a.b.report := h.report.regKeep (by decide)
  have value : HasWord u 5 (BitVec.ofNat 64 n) := word_set (validReg _ (by decide)) _
  have top : HasWord u 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  obtain ⟨r1,p2⟩ := one_store8 e p1 (base := 26) (src := 5) (by decide +kernel)
    (inst1002 u (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ a.b.report ptr value 0 rfl (by change a.b.report + 0 = _;simp) grant al
  let v := storeStep l.actualEntry 1002 u (a.physical a.b.report) 8 ((BitVec.ofNat 64 n).setWidth (8*8))
  change At (a := a) l v 1006 at p2
  have stored : bytes a v = reported a.b (bytes a s) n :=
    slot_store (s := u) (off := 1002) (w := BitVec.ofNat 64 n) e ⟨grant,g.counts⟩
  have sp : HasWord v 2 (a.b.fp .linuxRV) := top.storeKeep
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 0) (dst := 10) (by decide +kernel)
    (inst1006 v (e.controls _ p2.frame).2.1)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let t := regStep l.actualEntry 1006 v 10 0
  have middle := r1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 1002,fetchWidth (address l.actualEntry 1002) 1002,
    [(.write,reg u .x26,8)]⟩] u v at middle
  have loc : reg u .x26 = a.b.report := by
    change u.regs.get? .x26 = some a.b.report at ptr
    simp [reg,ptr]
  rw [loc] at middle
  have path : Path engine .linuxRV a.b (reportLog a.b) s t := by
    rw [reportLog,e.located.entry]
    exact r0.path.append (middle.append r2.path)
  exact ⟨t,.block path (reportScope e),⟨p3,sp.regKeep (by decide),
    slots.report g (savedBounds a) stored⟩,word_set (validReg _ (by decide)) _,stored⟩

end Quic.StreamOut.RISCV64
