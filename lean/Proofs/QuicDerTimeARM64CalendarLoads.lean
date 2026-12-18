import Proofs.QuicDerTimeARM64CalendarYear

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

structure DateReg (a : Invocation os) (s : State) (n off : Nat) : Prop where
  fields : FieldsAt a s n off
  year : reg s 20 = yearWord a.input n
  month : reg s 21 = (value a.input n 1)
  day : reg s 22 = (value a.input n 2)

def dateReadLog (b : Buffers) : List Event :=
  [⟨b.entry + 236,4,[(.read,frameBase b+120,16)]⟩]

theorem dateRead (e : Loaded load a) (c : YearReg a s n (yearWord a.input n) 236) :
    ∃ t, Runs a (dateReadLog a.b) s t ∧ DateReg a t n 240 := by
  have h := c.fields.live
  have a0 : frameBase a.b + 120 = a.b.field os.profile 1 := (fieldPlace a 1).symm
  have a1 : frameBase a.b + 128 = a.b.field os.profile 2 := (fieldPlace a 2).symm
  have p := h.atPC
  have rd0 : s.mem.canRead (s.sp+120) 8 = true := by
    have eq : s.sp+120 = a.b.field os.profile 1 := by
      rw [h.stack];exact a0
    rw [eq]
    exact Framed.read e p.frame _ _ (.inr (.inr (e.geometry.fieldInside (by decide))))
  have rd1 : s.mem.canRead (s.sp+120+8) 8 = true := by
    have eq : s.sp+120+8 = a.b.field os.profile 2 := by
      rw [h.stack,BitVec.add_assoc];exact a1
    rw [eq]
    exact Framed.read e p.frame _ _ (.inr (.inr (e.geometry.fieldInside (by decide))))
  let u60 := opa947dbf5 s
  have r59 := site59 e p (aligned_sp e h.stack) rd0 rd1
  have p60 : At a u60 240 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r59
  simp only [observe,h.stack,List.cons_append,List.nil_append] at run
  refine ⟨u60,run,⟨⟨⟨p60.pc,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,c.fields.data⟩,c.year,?_,?_⟩
  · change s.mem.read64 (s.sp+120) = _
    rw [h.stack]
    exact (congrArg (s.mem.read64) a0).trans (c.fields.read e 1 (by decide))
  · change s.mem.read64 (s.sp+120+8) = _
    rw [h.stack,BitVec.add_assoc]
    exact (congrArg (s.mem.read64) a1).trans (c.fields.read e 2 (by decide))

theorem dateReadScope (e : Loaded load a) :
    Scoped os.profile a.b (dateReadLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 236) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,frameBase a.b+120,16) from .inr (.inr (Geometry.inStack (frameStore e 120 16 (by decide) (by decide))))))) ?_
  exact Scoped.empty

structure ClockRegs (a : Invocation os) (s : State) (n off : Nat) : Prop where
  fields : FieldsAt a s n off
  year : reg s 20 = yearWord a.input n
  month : reg s 21 = (value a.input n 1)
  day : reg s 22 = (value a.input n 2)
  hour : reg s 9 = (value a.input n 3)
  minute : reg s 10 = (value a.input n 4)
  second : reg s 11 = (value a.input n 5)

def clockReadLog (b : Buffers) : List Event :=
  [⟨b.entry + 320,4,[(.read,frameBase b+136,16)]⟩,
   ⟨b.entry + 324,4,[(.read,frameBase b+152,8)]⟩]

theorem clockRead (e : Loaded load a) (c : DateReg a s n 320) :
    ∃ t, Runs a (clockReadLog a.b) s t ∧ ClockRegs a t n 328 := by
  have h := c.fields.live
  have a0 : frameBase a.b + 136 = a.b.field os.profile 3 := (fieldPlace a 3).symm
  have a1 : frameBase a.b + 144 = a.b.field os.profile 4 := (fieldPlace a 4).symm
  have a2 : frameBase a.b + 152 = a.b.field os.profile 5 := (fieldPlace a 5).symm
  have p := h.atPC
  have rd0 : s.mem.canRead (s.sp+136) 8 = true := by
    have eq : s.sp+136 = a.b.field os.profile 3 := by
      rw [h.stack];exact a0
    rw [eq]
    exact Framed.read e p.frame _ _ (.inr (.inr (e.geometry.fieldInside (by decide))))
  have rd1 : s.mem.canRead (s.sp+136+8) 8 = true := by
    have eq : s.sp+136+8 = a.b.field os.profile 4 := by
      rw [h.stack,BitVec.add_assoc];exact a1
    rw [eq]
    exact Framed.read e p.frame _ _ (.inr (.inr (e.geometry.fieldInside (by decide))))
  have rd2 : s.mem.canRead (s.sp+152) 8 = true := by
    have eq : s.sp+152 = a.b.field os.profile 5 := by
      rw [h.stack];exact a2
    rw [eq]
    exact Framed.read e p.frame _ _ (.inr (.inr (e.geometry.fieldInside (by decide))))
  let u81 := opa948abe9 s
  have r80 := site80 e p (aligned_sp e h.stack) rd0 rd1
  have p81 : At a u81 324 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u82 := opf9404feb u81
  have r81 := site81 e p81 (aligned_sp e h.stack) rd2
  have p82 : At a u82 328 := by
    refine ⟨?_,p81.live,p81.frame⟩
    change u81.pc + 4 = _
    rw [p81.pc,BitVec.add_assoc]
    rfl
  have run := r80.append (r81)
  have sp : u81.sp = frameBase a.b := h.stack
  simp only [observe,h.stack,sp,List.cons_append,List.nil_append] at run
  refine ⟨u82,run,⟨⟨⟨p82.pc,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,c.fields.data⟩,c.year,c.month,c.day,?_,?_,?_⟩
  · change s.mem.read64 (s.sp+136) = _
    rw [h.stack]
    exact (congrArg (s.mem.read64) a0).trans (c.fields.read e 3 (by decide))
  · change s.mem.read64 (s.sp+136+8) = _
    rw [h.stack,BitVec.add_assoc]
    exact (congrArg (s.mem.read64) a1).trans (c.fields.read e 4 (by decide))
  · change s.mem.read64 (s.sp+152) = _
    rw [h.stack]
    exact (congrArg (s.mem.read64) a2).trans (c.fields.read e 5 (by decide))

theorem clockReadScope (e : Loaded load a) :
    Scoped os.profile a.b (clockReadLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 320) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,frameBase a.b+136,16) from .inr (.inr (Geometry.inStack (frameStore e 136 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 324) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,frameBase a.b+152,8) from .inr (.inr (Geometry.inStack (frameStore e 152 8 (by decide) (by decide))))))) ?_
  exact Scoped.empty


end Quic.DerTime.ARM64
