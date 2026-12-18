import Proofs.QuicDerTimeYearValue
import Proofs.QuicDerTimeARM64YearGuards

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {n : Nat} {y : Address}

def plus100Log (b : Buffers) : List Event :=
  [⟨b.entry + 224,4,[]⟩]

theorem plus100 (e : Loaded load a) (c : YearReg a s n y 224) :
    ∃ t, Runs a (plus100Log a.b) s t ∧ YearReg a t n (y+100) 228 := by
  have h := c.fields.live
  have p := h.atPC
  let u57 := op91019294 s
  have r56 := site56 e p
  have p57 : At a u57 228 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r56
  refine ⟨_,run,⟨⟨⟨p57.pc,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,c.fields.data⟩,c.tag,?_⟩
  exact congrArg (· + 100) c.year

theorem plus100Scope (e : Loaded load a) :
    Scoped os.profile a.b (plus100Log a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 224) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def plus1900Log (b : Buffers) : List Event :=
  [⟨b.entry + 228,4,[]⟩]

theorem plus1900 (e : Loaded load a) (c : YearReg a s n y 228) :
    ∃ t, Runs a (plus1900Log a.b) s t ∧ YearReg a t n (y+1900) 232 := by
  have h := c.fields.live
  have p := h.atPC
  let u58 := op911db294 s
  have r57 := site57 e p
  have p58 : At a u58 232 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r57
  refine ⟨_,run,⟨⟨⟨p58.pc,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,c.fields.data⟩,c.tag,?_⟩
  exact congrArg (· + 1900) c.year

theorem plus1900Scope (e : Loaded load a) :
    Scoped os.profile a.b (plus1900Log a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 228) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.ARM64
