import Proofs.QuicDerTimeARM64YearRead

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

def badYearLog (b : Buffers) : List Event :=
  [⟨b.entry + 200,4,[]⟩,
   ⟨b.entry + 204,4,[]⟩]

theorem badYear (e : Loaded load a) (c : YearReg a s n y 200) :
    ∃ t, Runs a (badYearLog a.b) s t ∧ YearReg a t n y (if y = (-1 : Address) then 536 else 208) := by
  have h := c.fields.live
  have p := h.atPC
  let u51 := opb100069f s
  have r50 := site50 e p
  have p51 : At a u51 204 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site51 e p51
  have cond : ConditionHolds .EQ u51.pstate = decide (y = (-1 : Address)) := by
    unfold u51 opb100069f
    dsimp only
    rw [invalidYear,c.year]
    try rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if y = (-1 : Address) then 536 else 208)
  let z := {u51 with pc := dest}
  have jump : op54000a60 u51 = z := by
    unfold op54000a60 z dest
    rw [cond,p51.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r50.append q
  exact ⟨z,path,⟨⟨⟨rfl,p51.live,p51.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,c.fields.data⟩,c.tag,c.year⟩

theorem badYearScope (e : Loaded load a) :
    Scoped os.profile a.b (badYearLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 200) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 204) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def shortYearLog (b : Buffers) : List Event :=
  [⟨b.entry + 208,4,[]⟩,
   ⟨b.entry + 212,4,[]⟩]

theorem shortYear (e : Loaded load a) (c : YearReg a s n y 208) :
    ∃ t, Runs a (shortYearLog a.b) s t ∧ YearReg a t n y (if (BitVec.ofNat 64 a.input.tag.toNat) ≠ (23#64) then 232 else 216) := by
  have h := c.fields.live
  have p := h.atPC
  let u53 := opf1005eff s
  have r52 := site52 e p
  have p53 : At a u53 212 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site53 e p53
  have cond : ConditionHolds .NE u53.pstate = decide ((BitVec.ofNat 64 a.input.tag.toNat) ≠ (23#64)) := by
    unfold u53 opf1005eff
    dsimp only
    rw [different,c.tag]
    try rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if (BitVec.ofNat 64 a.input.tag.toNat) ≠ (23#64) then 232 else 216)
  let z := {u53 with pc := dest}
  have jump : op540000a1 u53 = z := by
    unfold op540000a1 z dest
    rw [cond,p53.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r52.append q
  exact ⟨z,path,⟨⟨⟨rfl,p53.live,p53.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,c.fields.data⟩,c.tag,c.year⟩

theorem shortYearScope (e : Loaded load a) :
    Scoped os.profile a.b (shortYearLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 208) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 212) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def centuryLog (b : Buffers) : List Event :=
  [⟨b.entry + 216,4,[]⟩,
   ⟨b.entry + 220,4,[]⟩]

theorem century (e : Loaded load a) (c : YearReg a s n y 216) :
    ∃ t, Runs a (centuryLog a.b) s t ∧ YearReg a t n y (if 50 ≤ y.toNat then 228 else 224) := by
  have h := c.fields.live
  have p := h.atPC
  let u55 := opf100ca9f s
  have r54 := site54 e p
  have p55 : At a u55 220 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site55 e p55
  have cond : ConditionHolds .CS u55.pstate = decide (50 ≤ y.toNat) := by
    unfold u55 opf100ca9f
    dsimp only
    rw [unsignedGE,c.year]
    try rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if 50 ≤ y.toNat then 228 else 224)
  let z := {u55 with pc := dest}
  have jump : op54000042 u55 = z := by
    unfold op54000042 z dest
    rw [cond,p55.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r54.append q
  exact ⟨z,path,⟨⟨⟨rfl,p55.live,p55.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,c.fields.data⟩,c.tag,c.year⟩

theorem centuryScope (e : Loaded load a) :
    Scoped os.profile a.b (centuryLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 216) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 220) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def zeroYearLog (b : Buffers) : List Event :=
  [⟨b.entry + 232,4,[]⟩]

theorem zeroYear (e : Loaded load a) (c : YearReg a s n y 232) :
    ∃ t, Runs a (zeroYearLog a.b) s t ∧ YearReg a t n y (if y = 0#64 then 536 else 236) := by
  have h := c.fields.live
  have p := h.atPC
  have q := site58 e p
  have cond : (reg s 20 == 0#64) = decide (y = 0#64) := by
    apply Bool.eq_iff_iff.mpr
    rw [c.year]; simp
  let dest := a.b.entry + BitVec.ofNat 64 (if y = 0#64 then 536 else 236)
  let z := {s with pc := dest}
  have jump : opb4000994 s = z := by
    unfold opb4000994 z dest
    rw [cond,p.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := q
  exact ⟨z,path,⟨⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,c.fields.data⟩,c.tag,c.year⟩

theorem zeroYearScope (e : Loaded load a) :
    Scoped os.profile a.b (zeroYearLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 232) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.ARM64
