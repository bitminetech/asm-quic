import Proofs.QuicConnTellRISCV64Setup
import Proofs.QuicConnTellRISCV64EndSites

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

def zeroLog (b : Buffers) : List Event :=
  [⟨address b.entry 504,fetchWidth (address b.entry 504) 504,[]⟩]

theorem zeroScope (e : Loaded l a) : Scoped .linuxRV a.b (zeroLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 504)
    (by change 504 + _ ≤ 536;have := (fw 504).2;omega) (fw 504).1 noAccess) ?_
  exact .empty


theorem completeReturn (e : Loaded l a) (c : Children RAMMachine)
    (act : Active l a s 504)
    (bank : Saved .linuxRV a.b (bytes a s) (saved a.initial)) :
    ∃ t, Route engine .linuxRV a.b c
        ((zeroLog a.b).map Observation.step ++ (restoreLog a.b).map Observation.step) s t ∧
      restores a t ∧ HasWord t 10 0 ∧ bytes a t = bytes a s := by
  let u0 := s
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_addi e (off := 504) p0 (src := 0) (dst := 10) (by decide +kernel)
    (inst504 u0 (e.controls _ p0.frame).2.1)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u1 := regStep l.actualEntry 504 u0 10 (0)
  change At (a := a) l u1 506 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 504,
    fetchWidth (address l.actualEntry 504) 504,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 10 (0) := word_set (validReg _ (by decide)) _
  have ready : Ready l a u1 := ⟨p1,HasWord.regKeep act.sp (by decide),bank⟩
  obtain ⟨t,run,rest,result,mem⟩ := epilogue e ready c (status := 0) h1
  exact ⟨t,.append (.block r0 (zeroScope e)) run,rest,result,mem⟩

end Quic.ConnTell.RISCV64
