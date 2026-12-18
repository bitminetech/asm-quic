import Proofs.QuicDerTimeX86YearRead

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

def badYearLog (b : Buffers) : List Event :=
  [⟨b.entry + 171,4,[]⟩,
   ⟨b.entry + 175,6,[]⟩]

theorem badYear (e : Loaded load a) (c : YearReg a s n y 171) :
    ∃ t, Runs a (badYearLog a.b) s t ∧ YearReg a t n y (if y = (-1 : Address) then 523 else 181) := by
  have h := c.fields.live
  have p := h.atPC
  let u46 := op4883fdff s
  have r45 := site45 e p
  have p46 : At a u46 175 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site46 e p46
  have cond : Cc.e.eval u46.flags = decide (y = (-1 : Address)) := by
    unfold u46 op4883fdff
    dsimp only
    rw [sameWord,c.year]
    try rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if y = (-1 : Address) then 523 else 181)
  let z := {u46 with rip := dest}
  have jump : op0f8456010000 u46 = z := by
    unfold op0f8456010000 z dest
    rw [cond,p46.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 175#64 + 6 + 342 = a.b.entry + BitVec.ofNat 64 523 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 523 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r45.append q
  simp only [observe,p.pc,p46.pc,List.cons_append,List.nil_append] at path
  exact ⟨z,path,⟨⟨⟨rfl,p46.live,p46.frame⟩,h.stack,h.bank,h.ambient⟩,c.fields.data⟩,c.tag,c.year⟩

theorem badYearScope (e : Loaded load a) :
    Scoped os.profile a.b (badYearLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 171) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 175) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def shortYearLog (b : Buffers) : List Event :=
  [⟨b.entry + 181,4,[]⟩,
   ⟨b.entry + 185,2,[]⟩]

theorem shortYear (e : Loaded load a) (c : YearReg a s n y 181) :
    ∃ t, Runs a (shortYearLog a.b) s t ∧ YearReg a t n y (if (BitVec.ofNat 64 a.input.tag.toNat) ≠ (23#64) then 204 else 187) := by
  have h := c.fields.live
  have p := h.atPC
  let u48 := op4983fd17 s
  have r47 := site47 e p
  have p48 : At a u48 185 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site48 e p48
  have cond : Cc.ne.eval u48.flags = decide ((BitVec.ofNat 64 a.input.tag.toNat) ≠ (23#64)) := by
    unfold u48 op4983fd17
    dsimp only
    rw [different,c.tag]
    try rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if (BitVec.ofNat 64 a.input.tag.toNat) ≠ (23#64) then 204 else 187)
  let z := {u48 with rip := dest}
  have jump : op7511 u48 = z := by
    unfold op7511 z dest
    rw [cond,p48.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 185#64 + 2 + 17 = a.b.entry + BitVec.ofNat 64 204 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 204 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r47.append q
  simp only [observe,p.pc,p48.pc,List.cons_append,List.nil_append] at path
  exact ⟨z,path,⟨⟨⟨rfl,p48.live,p48.frame⟩,h.stack,h.bank,h.ambient⟩,c.fields.data⟩,c.tag,c.year⟩

theorem shortYearScope (e : Loaded load a) :
    Scoped os.profile a.b (shortYearLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 181) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 185) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def centuryLog (b : Buffers) : List Event :=
  [⟨b.entry + 187,4,[]⟩,
   ⟨b.entry + 191,2,[]⟩]

theorem century (e : Loaded load a) (c : YearReg a s n y 187) :
    ∃ t, Runs a (centuryLog a.b) s t ∧ YearReg a t n y (if 50 ≤ y.toNat then 197 else 193) := by
  have h := c.fields.live
  have p := h.atPC
  let u50 := op4883fd32 s
  have r49 := site49 e p
  have p50 : At a u50 191 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site50 e p50
  have cond : Cc.ae.eval u50.flags = decide (50 ≤ y.toNat) := by
    unfold u50 op4883fd32
    dsimp only
    rw [unsignedGE,c.year]
    try rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if 50 ≤ y.toNat then 197 else 193)
  let z := {u50 with rip := dest}
  have jump : op7304 u50 = z := by
    unfold op7304 z dest
    rw [cond,p50.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 191#64 + 2 + 4 = a.b.entry + BitVec.ofNat 64 197 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 197 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r49.append q
  simp only [observe,p.pc,p50.pc,List.cons_append,List.nil_append] at path
  exact ⟨z,path,⟨⟨⟨rfl,p50.live,p50.frame⟩,h.stack,h.bank,h.ambient⟩,c.fields.data⟩,c.tag,c.year⟩

theorem centuryScope (e : Loaded load a) :
    Scoped os.profile a.b (centuryLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 187) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 191) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def zeroYearLog (b : Buffers) : List Event :=
  [⟨b.entry + 204,3,[]⟩,
   ⟨b.entry + 207,6,[]⟩]

theorem zeroYear (e : Loaded load a) (c : YearReg a s n y 204) :
    ∃ t, Runs a (zeroYearLog a.b) s t ∧ YearReg a t n y (if y = 0#64 then 523 else 213) := by
  have h := c.fields.live
  have p := h.atPC
  let u54 := op4885ed s
  have r53 := site53 e p
  have p54 : At a u54 207 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site54 e p54
  have cond : Cc.e.eval u54.flags = decide (y = 0#64) := by
    unfold u54 op4885ed
    dsimp only
    rw [testZero,c.year]
    try rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if y = 0#64 then 523 else 213)
  let z := {u54 with rip := dest}
  have jump : op0f8436010000 u54 = z := by
    unfold op0f8436010000 z dest
    rw [cond,p54.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 207#64 + 6 + 310 = a.b.entry + BitVec.ofNat 64 523 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 523 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r53.append q
  simp only [observe,p.pc,p54.pc,List.cons_append,List.nil_append] at path
  exact ⟨z,path,⟨⟨⟨rfl,p54.live,p54.frame⟩,h.stack,h.bank,h.ambient⟩,c.fields.data⟩,c.tag,c.year⟩

theorem zeroYearScope (e : Loaded load a) :
    Scoped os.profile a.b (zeroYearLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 204) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 207) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.X86_64
