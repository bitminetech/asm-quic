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

structure IndexedDate (a : Invocation os) (s : Cpu) (n off : Nat) : Prop where
  fields : FieldsAt a s n off
  year : s.regs.rbp = yearWord a.input n
  month : s.regs.r12 = (value a.input n 1)
  day : s.regs.r13 = (value a.input n 2)
  index : s.regs.rax = ((value a.input n 1) - 1#64)

theorem IndexedDate.date {off : Nat} (c : IndexedDate a s n off) : DateReg a s n off :=
  ⟨c.fields,c.year,c.month,c.day⟩

def monthIndexLog (b : Buffers) : List Event :=
  [⟨b.entry + 223,5,[]⟩]

theorem monthValue (m : Address) :
    m + (-1) = m - 1#64 := by rw [BitVec.sub_eq_add_neg]; rfl

def nextMonth (s : Cpu) (v : Address) : Cpu :=
  {s with regs := {s.regs with rax := v},rip := s.rip+5}

theorem monthState (c : DateReg a s n 223) (v : Address)
    (hv : v = value a.input n 1 - 1#64) : IndexedDate a (nextMonth s v) n 228 := by
  have h := c.fields.live
  have p := h.atPC
  have pc : s.rip+5 = (buffers a).entry + BitVec.ofNat 64 228 := by
    rw [p.pc,BitVec.add_assoc];rfl
  exact ⟨⟨⟨⟨pc,p.live,p.frame⟩,h.stack,h.bank,h.ambient⟩,c.fields.data⟩,c.year,c.month,c.day,hv⟩

theorem monthIndex (e : Loaded load a) (c : DateReg a s n 223) :
    ∃ t, Runs a (monthIndexLog a.b) s t ∧ IndexedDate a t n 228 := by
  have p := c.fields.live.atPC
  have run := site57 e p
  simp only [observe,p.pc] at run
  refine ⟨_,run,monthState c (s.regs.r12+(-1)) ?_⟩
  rw [monthValue,c.month]

theorem monthIndexScope (e : Loaded load a) :
    Scoped os.profile a.b (monthIndexLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 223) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def monthRangeLog (b : Buffers) : List Event :=
  [⟨b.entry + 228,4,[]⟩,
   ⟨b.entry + 232,6,[]⟩]

theorem monthRange (e : Loaded load a) (c : IndexedDate a s n 228) :
    ∃ t, Runs a (monthRangeLog a.b) s t ∧ IndexedDate a t n (if 11 < ((value a.input n 1) - 1#64).toNat then 523 else 238) := by
  have h := c.fields.live
  have p := h.atPC
  let u59 := op4883f80b s
  have r58 := site58 e p
  have p59 : At a u59 232 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site59 e p59
  have cond : Cc.a.eval u59.flags = decide (11 < ((value a.input n 1) - 1#64).toNat) := by
    unfold u59 op4883f80b
    dsimp only
    rw [unsignedHi,c.index]
    try rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if 11 < ((value a.input n 1) - 1#64).toNat then 523 else 238)
  let z := {u59 with rip := dest}
  have jump : op0f871d010000 u59 = z := by
    unfold op0f871d010000 z dest
    rw [cond,p59.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 232#64 + 6 + 285 = a.b.entry + BitVec.ofNat 64 523 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 523 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r58.append q
  simp only [observe,p.pc,p59.pc,List.cons_append,List.nil_append] at path
  exact ⟨z,path,⟨⟨⟨rfl,p59.live,p59.frame⟩,h.stack,h.bank,h.ambient⟩,c.fields.data⟩,c.year,c.month,c.day,c.index⟩

theorem monthRangeScope (e : Loaded load a) :
    Scoped os.profile a.b (monthRangeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 228) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 232) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def noDayLog (b : Buffers) : List Event :=
  [⟨b.entry + 238,3,[]⟩,
   ⟨b.entry + 241,6,[]⟩]

theorem noDay (e : Loaded load a) (c : DateReg a s n 238) :
    ∃ t, Runs a (noDayLog a.b) s t ∧ DateReg a t n (if (value a.input n 2) = 0#64 then 523 else 247) := by
  have h := c.fields.live
  have p := h.atPC
  let u61 := op4d85ed s
  have r60 := site60 e p
  have p61 : At a u61 241 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site61 e p61
  have cond : Cc.e.eval u61.flags = decide ((value a.input n 2) = 0#64) := by
    unfold u61 op4d85ed
    dsimp only
    rw [testZero,c.day]
    try rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if (value a.input n 2) = 0#64 then 523 else 247)
  let z := {u61 with rip := dest}
  have jump : op0f8414010000 u61 = z := by
    unfold op0f8414010000 z dest
    rw [cond,p61.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 241#64 + 6 + 276 = a.b.entry + BitVec.ofNat 64 523 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 523 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r60.append q
  simp only [observe,p.pc,p61.pc,List.cons_append,List.nil_append] at path
  exact ⟨z,path,⟨⟨⟨rfl,p61.live,p61.frame⟩,h.stack,h.bank,h.ambient⟩,c.fields.data⟩,c.year,c.month,c.day⟩

theorem noDayScope (e : Loaded load a) :
    Scoped os.profile a.b (noDayLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 238) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 241) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def isFebLog (b : Buffers) : List Event :=
  [⟨b.entry + 247,4,[]⟩,
   ⟨b.entry + 251,2,[]⟩]

theorem isFeb (e : Loaded load a) (c : DateReg a s n 247) :
    ∃ t, Runs a (isFebLog a.b) s t ∧ DateReg a t n (if (value a.input n 1) = (2#64) then 271 else 253) := by
  have h := c.fields.live
  have p := h.atPC
  let u63 := op4983fc02 s
  have r62 := site62 e p
  have p63 : At a u63 251 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site63 e p63
  have cond : Cc.e.eval u63.flags = decide ((value a.input n 1) = (2#64)) := by
    unfold u63 op4983fc02
    dsimp only
    rw [sameWord,c.month]
    try rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if (value a.input n 1) = (2#64) then 271 else 253)
  let z := {u63 with rip := dest}
  have jump : op7412 u63 = z := by
    unfold op7412 z dest
    rw [cond,p63.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 251#64 + 2 + 18 = a.b.entry + BitVec.ofNat 64 271 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 271 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r62.append q
  simp only [observe,p.pc,p63.pc,List.cons_append,List.nil_append] at path
  exact ⟨z,path,⟨⟨⟨rfl,p63.live,p63.frame⟩,h.stack,h.bank,h.ambient⟩,c.fields.data⟩,c.year,c.month,c.day⟩

theorem isFebScope (e : Loaded load a) :
    Scoped os.profile a.b (isFebLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 247) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 251) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.X86_64
