import Proofs.QuicDerTimeX86CalendarLoads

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

variable {n : Nat}

def hourRangeLog (b : Buffers) : List Event :=
  [⟨b.entry + 329,4,[]⟩,
   ⟨b.entry + 333,6,[]⟩]

theorem hourRange (e : Loaded load a) (c : ClockRegs a s n 329) :
    ∃ t, Runs a (hourRangeLog a.b) s t ∧ ClockRegs a t n (if 23 < (value a.input n 3).toNat then 523 else 339) := by
  have h := c.fields.live
  have p := h.atPC
  let u86 := op4883f817 s
  have r85 := site85 e p
  have p86 : At a u86 333 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site86 e p86
  have cond : Cc.a.eval u86.flags = decide (23 < (value a.input n 3).toNat) := by
    unfold u86 op4883f817
    dsimp only
    rw [unsignedHi,c.hour]
    try rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if 23 < (value a.input n 3).toNat then 523 else 339)
  let z := {u86 with rip := dest}
  have jump : op0f87b8000000 u86 = z := by
    unfold op0f87b8000000 z dest
    rw [cond,p86.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 333#64 + 6 + 184 = a.b.entry + BitVec.ofNat 64 523 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 523 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r85.append q
  simp only [observe,p.pc,p86.pc,List.cons_append,List.nil_append] at path
  exact ⟨z,path,⟨⟨⟨rfl,p86.live,p86.frame⟩,h.stack,h.bank,h.ambient⟩,c.fields.data⟩,c.year,c.month,c.day,c.hour,c.minute,c.second⟩

theorem hourRangeScope (e : Loaded load a) :
    Scoped os.profile a.b (hourRangeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 329) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 333) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def minuteRangeLog (b : Buffers) : List Event :=
  [⟨b.entry + 339,4,[]⟩,
   ⟨b.entry + 343,6,[]⟩]

theorem minuteRange (e : Loaded load a) (c : ClockRegs a s n 339) :
    ∃ t, Runs a (minuteRangeLog a.b) s t ∧ ClockRegs a t n (if 59 < (value a.input n 4).toNat then 523 else 349) := by
  have h := c.fields.live
  have p := h.atPC
  let u88 := op4883fa3b s
  have r87 := site87 e p
  have p88 : At a u88 343 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site88 e p88
  have cond : Cc.a.eval u88.flags = decide (59 < (value a.input n 4).toNat) := by
    unfold u88 op4883fa3b
    dsimp only
    rw [unsignedHi,c.minute]
    try rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if 59 < (value a.input n 4).toNat then 523 else 349)
  let z := {u88 with rip := dest}
  have jump : op0f87ae000000 u88 = z := by
    unfold op0f87ae000000 z dest
    rw [cond,p88.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 343#64 + 6 + 174 = a.b.entry + BitVec.ofNat 64 523 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 523 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r87.append q
  simp only [observe,p.pc,p88.pc,List.cons_append,List.nil_append] at path
  exact ⟨z,path,⟨⟨⟨rfl,p88.live,p88.frame⟩,h.stack,h.bank,h.ambient⟩,c.fields.data⟩,c.year,c.month,c.day,c.hour,c.minute,c.second⟩

theorem minuteRangeScope (e : Loaded load a) :
    Scoped os.profile a.b (minuteRangeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 339) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 343) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def secondRangeLog (b : Buffers) : List Event :=
  [⟨b.entry + 349,4,[]⟩,
   ⟨b.entry + 353,6,[]⟩]

theorem secondRange (e : Loaded load a) (c : ClockRegs a s n 349) :
    ∃ t, Runs a (secondRangeLog a.b) s t ∧ ClockRegs a t n (if 59 < (value a.input n 5).toNat then 523 else 359) := by
  have h := c.fields.live
  have p := h.atPC
  let u90 := op4883f93b s
  have r89 := site89 e p
  have p90 : At a u90 353 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site90 e p90
  have cond : Cc.a.eval u90.flags = decide (59 < (value a.input n 5).toNat) := by
    unfold u90 op4883f93b
    dsimp only
    rw [unsignedHi,c.second]
    try rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if 59 < (value a.input n 5).toNat then 523 else 359)
  let z := {u90 with rip := dest}
  have jump : op0f87a4000000 u90 = z := by
    unfold op0f87a4000000 z dest
    rw [cond,p90.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 353#64 + 6 + 164 = a.b.entry + BitVec.ofNat 64 523 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 523 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r89.append q
  simp only [observe,p.pc,p90.pc,List.cons_append,List.nil_append] at path
  exact ⟨z,path,⟨⟨⟨rfl,p90.live,p90.frame⟩,h.stack,h.bank,h.ambient⟩,c.fields.data⟩,c.year,c.month,c.day,c.hour,c.minute,c.second⟩

theorem secondRangeScope (e : Loaded load a) :
    Scoped os.profile a.b (secondRangeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 349) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 353) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.X86_64
