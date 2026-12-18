import Proofs.QuicDerTimeARM64CalendarLoads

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

def hourRangeLog (b : Buffers) : List Event :=
  [⟨b.entry + 328,4,[]⟩,
   ⟨b.entry + 332,4,[]⟩]

theorem hourRange (e : Loaded load a) (c : ClockRegs a s n 328) :
    ∃ t, Runs a (hourRangeLog a.b) s t ∧ ClockRegs a t n (if 23 < (value a.input n 3).toNat then 536 else 336) := by
  have h := c.fields.live
  have p := h.atPC
  let u83 := opf1005d3f s
  have r82 := site82 e p
  have p83 : At a u83 332 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site83 e p83
  have cond : ConditionHolds .HI u83.pstate = decide (23 < (value a.input n 3).toNat) := by
    unfold u83 opf1005d3f
    dsimp only
    rw [unsignedHi,c.hour]
    try rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if 23 < (value a.input n 3).toNat then 536 else 336)
  let z := {u83 with pc := dest}
  have jump : op54000668 u83 = z := by
    unfold op54000668 z dest
    rw [cond,p83.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r82.append q
  exact ⟨z,path,⟨⟨⟨rfl,p83.live,p83.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,c.fields.data⟩,c.year,c.month,c.day,c.hour,c.minute,c.second⟩

theorem hourRangeScope (e : Loaded load a) :
    Scoped os.profile a.b (hourRangeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 328) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 332) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def minuteRangeLog (b : Buffers) : List Event :=
  [⟨b.entry + 336,4,[]⟩,
   ⟨b.entry + 340,4,[]⟩]

theorem minuteRange (e : Loaded load a) (c : ClockRegs a s n 336) :
    ∃ t, Runs a (minuteRangeLog a.b) s t ∧ ClockRegs a t n (if 59 < (value a.input n 4).toNat then 536 else 344) := by
  have h := c.fields.live
  have p := h.atPC
  let u85 := opf100ed5f s
  have r84 := site84 e p
  have p85 : At a u85 340 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site85 e p85
  have cond : ConditionHolds .HI u85.pstate = decide (59 < (value a.input n 4).toNat) := by
    unfold u85 opf100ed5f
    dsimp only
    rw [unsignedHi,c.minute]
    try rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if 59 < (value a.input n 4).toNat then 536 else 344)
  let z := {u85 with pc := dest}
  have jump : op54000628 u85 = z := by
    unfold op54000628 z dest
    rw [cond,p85.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r84.append q
  exact ⟨z,path,⟨⟨⟨rfl,p85.live,p85.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,c.fields.data⟩,c.year,c.month,c.day,c.hour,c.minute,c.second⟩

theorem minuteRangeScope (e : Loaded load a) :
    Scoped os.profile a.b (minuteRangeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 336) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 340) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def secondRangeLog (b : Buffers) : List Event :=
  [⟨b.entry + 344,4,[]⟩,
   ⟨b.entry + 348,4,[]⟩]

theorem secondRange (e : Loaded load a) (c : ClockRegs a s n 344) :
    ∃ t, Runs a (secondRangeLog a.b) s t ∧ ClockRegs a t n (if 59 < (value a.input n 5).toNat then 536 else 352) := by
  have h := c.fields.live
  have p := h.atPC
  let u87 := opf100ed7f s
  have r86 := site86 e p
  have p87 : At a u87 348 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site87 e p87
  have cond : ConditionHolds .HI u87.pstate = decide (59 < (value a.input n 5).toNat) := by
    unfold u87 opf100ed7f
    dsimp only
    rw [unsignedHi,c.second]
    try rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if 59 < (value a.input n 5).toNat then 536 else 352)
  let z := {u87 with pc := dest}
  have jump : op540005e8 u87 = z := by
    unfold op540005e8 z dest
    rw [cond,p87.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r86.append q
  exact ⟨z,path,⟨⟨⟨rfl,p87.live,p87.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,c.fields.data⟩,c.year,c.month,c.day,c.hour,c.minute,c.second⟩

theorem secondRangeScope (e : Loaded load a) :
    Scoped os.profile a.b (secondRangeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 344) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 348) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.ARM64
