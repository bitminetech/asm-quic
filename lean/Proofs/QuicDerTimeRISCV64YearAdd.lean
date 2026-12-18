import Proofs.QuicDerTimeYearValue
import Proofs.QuicDerTimeRISCV64YearGuards

noncomputable section
namespace Quic.DerTime.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {n : Nat} {y : Address}

def plus100Log (b : Buffers) : List Event :=
  [⟨b.entry + 186,4,[]⟩]

theorem plus100 (e : Loaded load a) (c : YearReg a s n y 186) :
    ∃ t, Runs a (plus100Log a.b) s t ∧ YearReg a t n (y+100) 190 := by
  have h := c.fields.live
  have p : At (a := a) load s 186 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  obtain ⟨r,f⟩ := one_addi e p (by decide) (src := 18) (dst := 18)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall]) _ c.year 100 rfl
  let u := regStep load.actualEntry 186 s 18 (y+100)
  change At (a := a) load u 190 at f
  simp only [observe,e.width] at r
  refine ⟨u,?_,⟨⟨?_,h.frame.mem f.frame rfl,h.stack.regKeep (by decide),h.bank,
    h.out.regKeep (by decide)⟩,c.fields.data⟩,c.tag.regKeep (by decide),word_set (validReg _ (by decide)) _⟩
  · unfold plus100Log
    rw [e.link.current];exact r
  · rw [e.link.current];exact f.pc

theorem plus100Scope (e : Loaded load a) :
    Scoped .linuxRV a.b (plus100Log a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 186) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def plus1900Log (b : Buffers) : List Event :=
  [⟨b.entry + 190,4,[]⟩]

theorem plus1900 (e : Loaded load a) (c : YearReg a s n y 190) :
    ∃ t, Runs a (plus1900Log a.b) s t ∧ YearReg a t n (y+1900) 194 := by
  have h := c.fields.live
  have p : At (a := a) load s 190 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  obtain ⟨r,f⟩ := one_addi e p (by decide) (src := 18) (dst := 18)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall]) _ c.year 1900 rfl
  let u := regStep load.actualEntry 190 s 18 (y+1900)
  change At (a := a) load u 194 at f
  simp only [observe,e.width] at r
  refine ⟨u,?_,⟨⟨?_,h.frame.mem f.frame rfl,h.stack.regKeep (by decide),h.bank,
    h.out.regKeep (by decide)⟩,c.fields.data⟩,c.tag.regKeep (by decide),word_set (validReg _ (by decide)) _⟩
  · unfold plus1900Log
    rw [e.link.current];exact r
  · rw [e.link.current];exact f.pc

theorem plus1900Scope (e : Loaded load a) :
    Scoped .linuxRV a.b (plus1900Log a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 190) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.RISCV64
