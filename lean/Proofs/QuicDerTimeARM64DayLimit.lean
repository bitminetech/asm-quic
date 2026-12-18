import Proofs.QuicDerTimeDays
import Proofs.QuicDerTimeARM64Arithmetic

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

structure Limited (a : Invocation os) (s : State) (n off : Nat) : Prop where
  fields : FieldsAt a s n off
  year : reg s 20 = yearWord a.input n
  month : reg s 21 = (value a.input n 1)
  day : reg s 22 = (value a.input n 2)
  limit : reg s 9 = (dayWord a.input n)

theorem Limited.date {off : Nat} (c : Limited a s n off) : DateReg a s n off :=
  ⟨c.fields,c.year,c.month,c.day⟩

def dayRangeLog (b : Buffers) : List Event :=
  [⟨b.entry + 312,4,[]⟩,
   ⟨b.entry + 316,4,[]⟩]

theorem dayRange (e : Loaded load a) (c : Limited a s n 312) :
    ∃ t, Runs a (dayRangeLog a.b) s t ∧ Limited a t n (if (dayWord a.input n).toNat < (value a.input n 2).toNat then 536 else 320) := by
  have h := c.fields.live
  have p := h.atPC
  let u79 := opeb0902df s
  have r78 := site78 e p
  have p79 : At a u79 316 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site79 e p79
  have cond : ConditionHolds .HI u79.pstate = decide ((dayWord a.input n).toNat < (value a.input n 2).toNat) := by
    unfold u79 opeb0902df
    dsimp only
    rw [unsignedHi,c.day,c.limit]
    try rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if (dayWord a.input n).toNat < (value a.input n 2).toNat then 536 else 320)
  let z := {u79 with pc := dest}
  have jump : op540006e8 u79 = z := by
    unfold op540006e8 z dest
    rw [cond,p79.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r78.append q
  exact ⟨z,path,⟨⟨⟨rfl,p79.live,p79.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,c.fields.data⟩,c.year,c.month,c.day,c.limit⟩

theorem dayRangeScope (e : Loaded load a) :
    Scoped os.profile a.b (dayRangeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 312) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 316) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.ARM64
