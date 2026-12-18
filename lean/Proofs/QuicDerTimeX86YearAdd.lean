import Proofs.QuicDerTimeYearValue
import Proofs.QuicDerTimeX86YearGuards

namespace Quic.DerTime.X86_64

open X86
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {n : Nat} {y : Address}

def plus100Log (b : Buffers) : List Event :=
  [⟨b.entry + 193,4,[]⟩]

theorem plus100 (e : Loaded load a) (c : YearReg a s n y 193) :
    ∃ t, Runs a (plus100Log a.b) s t ∧ YearReg a t n (y+100) 197 := by
  have h := c.fields.live
  have p := h.atPC
  let u52 := op4883c564 s
  have r51 := site51 e p
  have p52 : At a u52 197 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r51
  simp only [observe,p.pc,List.cons_append,List.nil_append] at run
  refine ⟨_,run,⟨⟨⟨p52.pc,p.live,p.frame⟩,h.stack,h.bank,h.ambient⟩,c.fields.data⟩,c.tag,?_⟩
  exact congrArg (· + 100) c.year

theorem plus100Scope (e : Loaded load a) :
    Scoped os.profile a.b (plus100Log a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 193) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def plus1900Log (b : Buffers) : List Event :=
  [⟨b.entry + 197,7,[]⟩]

theorem plus1900 (e : Loaded load a) (c : YearReg a s n y 197) :
    ∃ t, Runs a (plus1900Log a.b) s t ∧ YearReg a t n (y+1900) 204 := by
  have h := c.fields.live
  have p := h.atPC
  let u53 := op4881c56c070000 s
  have r52 := site52 e p
  have p53 : At a u53 204 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 7 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r52
  simp only [observe,p.pc,List.cons_append,List.nil_append] at run
  refine ⟨_,run,⟨⟨⟨p53.pc,p.live,p.frame⟩,h.stack,h.bank,h.ambient⟩,c.fields.data⟩,c.tag,?_⟩
  exact congrArg (· + 1900) c.year

theorem plus1900Scope (e : Loaded load a) :
    Scoped os.profile a.b (plus1900Log a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 197) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.X86_64
