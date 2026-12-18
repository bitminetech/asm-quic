import Proofs.QuicDerTimeARM64Centuries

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

variable {n : Nat}

def leapLog (b : Buffers) : List Event :=
  [⟨b.entry + 300,4,[]⟩,
   ⟨b.entry + 304,4,[]⟩,
   ⟨b.entry + 308,4,[]⟩]

theorem leapDays (e : Loaded load a) (c : Selected a s n 300)
    (feb : value a.input n 1 = 2#64) :
    ∃ t, Runs a (leapLog a.b) s t ∧ Limited a t n 312 := by
  have eq : (if (selectYear (yearWord a.input n) &&& 3#64) = 0#64 then 1#64 else 0#64) + 28 =
      dayWord a.input n := by
    unfold dayWord
    rw [feb]
    exact february _
  have h := c.fields.live
  have p := h.atPC
  let u76 := opf240055f s
  have r75 := site75 e p
  have p76 : At a u76 304 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u77 := op9a9f17e9 u76
  have r76 := site76 e p76
  have p77 : At a u77 308 := by
    refine ⟨?_,p76.live,p76.frame⟩
    change u76.pc + 4 = _
    rw [p76.pc,BitVec.add_assoc]
    rfl
  let u78 := op91007129 u77
  have r77 := site77 e p77
  have p78 : At a u78 312 := by
    refine ⟨?_,p77.live,p77.frame⟩
    change u77.pc + 4 = _
    rw [p77.pc,BitVec.add_assoc]
    rfl
  have run := r75.append (r76.append (r77))
  refine ⟨u78,run,⟨⟨⟨p78.pc,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,c.fields.data⟩,c.year,c.month,c.day,?_⟩
  change (if !((reg s 10 &&& 3#64) == 0#64) then 0#64 else 1#64) + 28 = _
  rw [c.selected]
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,ite_not]
  exact eq

theorem leapScope (e : Loaded load a) :
    Scoped os.profile a.b (leapLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 300) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 304) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 308) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.ARM64
