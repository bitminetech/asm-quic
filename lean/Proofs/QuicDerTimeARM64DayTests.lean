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

structure IndexedDate (a : Invocation os) (s : State) (n off : Nat) : Prop where
  fields : FieldsAt a s n off
  year : reg s 20 = yearWord a.input n
  month : reg s 21 = (value a.input n 1)
  day : reg s 22 = (value a.input n 2)
  index : reg s 9 = ((value a.input n 1) - 1#64)

theorem IndexedDate.date {off : Nat} (c : IndexedDate a s n off) : DateReg a s n off :=
  ⟨c.fields,c.year,c.month,c.day⟩

def monthIndexLog (b : Buffers) : List Event :=
  [⟨b.entry + 240,4,[]⟩]

theorem monthIndex (e : Loaded load a) (c : DateReg a s n 240) :
    ∃ t, Runs a (monthIndexLog a.b) s t ∧ IndexedDate a t n 244 := by
  have h := c.fields.live
  have p := h.atPC
  let u61 := opd10006a9 s
  have r60 := site60 e p
  have p61 : At a u61 244 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r60
  refine ⟨_,run,⟨⟨⟨p61.pc,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,c.fields.data⟩,c.year,c.month,c.day,?_⟩
  change reg s 21 - 1 = _
  rw [c.month]
  bv_omega

theorem monthIndexScope (e : Loaded load a) :
    Scoped os.profile a.b (monthIndexLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 240) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def monthRangeLog (b : Buffers) : List Event :=
  [⟨b.entry + 244,4,[]⟩,
   ⟨b.entry + 248,4,[]⟩]

theorem monthRange (e : Loaded load a) (c : IndexedDate a s n 244) :
    ∃ t, Runs a (monthRangeLog a.b) s t ∧ IndexedDate a t n (if 11 < ((value a.input n 1) - 1#64).toNat then 536 else 252) := by
  have h := c.fields.live
  have p := h.atPC
  let u62 := opf1002d3f s
  have r61 := site61 e p
  have p62 : At a u62 248 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site62 e p62
  have cond : ConditionHolds .HI u62.pstate = decide (11 < ((value a.input n 1) - 1#64).toNat) := by
    unfold u62 opf1002d3f
    dsimp only
    rw [unsignedHi,c.index]
    try rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if 11 < ((value a.input n 1) - 1#64).toNat then 536 else 252)
  let z := {u62 with pc := dest}
  have jump : op54000908 u62 = z := by
    unfold op54000908 z dest
    rw [cond,p62.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r61.append q
  exact ⟨z,path,⟨⟨⟨rfl,p62.live,p62.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,c.fields.data⟩,c.year,c.month,c.day,c.index⟩

theorem monthRangeScope (e : Loaded load a) :
    Scoped os.profile a.b (monthRangeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 244) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 248) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def noDayLog (b : Buffers) : List Event :=
  [⟨b.entry + 252,4,[]⟩]

theorem noDay (e : Loaded load a) (c : DateReg a s n 252) :
    ∃ t, Runs a (noDayLog a.b) s t ∧ DateReg a t n (if (value a.input n 2) = 0#64 then 536 else 256) := by
  have h := c.fields.live
  have p := h.atPC
  have q := site63 e p
  have cond : (reg s 22 == 0#64) = decide ((value a.input n 2) = 0#64) := by
    apply Bool.eq_iff_iff.mpr
    rw [c.day]; simp
  let dest := a.b.entry + BitVec.ofNat 64 (if (value a.input n 2) = 0#64 then 536 else 256)
  let z := {s with pc := dest}
  have jump : opb40008f6 s = z := by
    unfold opb40008f6 z dest
    rw [cond,p.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := q
  exact ⟨z,path,⟨⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,c.fields.data⟩,c.year,c.month,c.day⟩

theorem noDayScope (e : Loaded load a) :
    Scoped os.profile a.b (noDayLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 252) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def isFebLog (b : Buffers) : List Event :=
  [⟨b.entry + 256,4,[]⟩,
   ⟨b.entry + 260,4,[]⟩]

theorem isFeb (e : Loaded load a) (c : DateReg a s n 256) :
    ∃ t, Runs a (isFebLog a.b) s t ∧ DateReg a t n (if (value a.input n 1) = (2#64) then 280 else 264) := by
  have h := c.fields.live
  have p := h.atPC
  let u65 := opf1000abf s
  have r64 := site64 e p
  have p65 : At a u65 260 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site65 e p65
  have cond : ConditionHolds .EQ u65.pstate = decide ((value a.input n 1) = (2#64)) := by
    unfold u65 opf1000abf
    dsimp only
    rw [sameWord,c.month]
    try rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if (value a.input n 1) = (2#64) then 280 else 264)
  let z := {u65 with pc := dest}
  have jump : op540000a0 u65 = z := by
    unfold op540000a0 z dest
    rw [cond,p65.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r64.append q
  exact ⟨z,path,⟨⟨⟨rfl,p65.live,p65.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,c.fields.data⟩,c.year,c.month,c.day⟩

theorem isFebScope (e : Loaded load a) :
    Scoped os.profile a.b (isFebLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 256) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 260) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.ARM64
