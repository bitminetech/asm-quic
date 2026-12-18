import Proofs.QuicDerTimeDays
import Proofs.QuicDerTimeX86Arithmetic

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

structure Limited (a : Invocation os) (s : Cpu) (n off : Nat) : Prop where
  fields : FieldsAt a s n off
  year : s.regs.rbp = yearWord a.input n
  month : s.regs.r12 = (value a.input n 1)
  day : s.regs.r13 = (value a.input n 2)
  limit : s.regs.rax = (dayWord a.input n)

theorem Limited.date {off : Nat} (c : Limited a s n off) : DateReg a s n off :=
  ⟨c.fields,c.year,c.month,c.day⟩

def dayRangeLog (b : Buffers) : List Event :=
  [⟨b.entry + 305,3,[]⟩,
   ⟨b.entry + 308,6,[]⟩]

theorem dayRange (e : Loaded load a) (c : Limited a s n 305) :
    ∃ t, Runs a (dayRangeLog a.b) s t ∧ Limited a t n (if (dayWord a.input n).toNat < (value a.input n 2).toNat then 523 else 314) := by
  have h := c.fields.live
  have p := h.atPC
  let u81 := op4939c5 s
  have r80 := site80 e p
  have p81 : At a u81 308 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site81 e p81
  have cond : Cc.a.eval u81.flags = decide ((dayWord a.input n).toNat < (value a.input n 2).toNat) := by
    unfold u81 op4939c5
    dsimp only
    rw [unsignedHi,c.day,c.limit]
    try rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if (dayWord a.input n).toNat < (value a.input n 2).toNat then 523 else 314)
  let z := {u81 with rip := dest}
  have jump : op0f87d1000000 u81 = z := by
    unfold op0f87d1000000 z dest
    rw [cond,p81.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 308#64 + 6 + 209 = a.b.entry + BitVec.ofNat 64 523 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 523 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r80.append q
  simp only [observe,p.pc,p81.pc,List.cons_append,List.nil_append] at path
  exact ⟨z,path,⟨⟨⟨rfl,p81.live,p81.frame⟩,h.stack,h.bank,h.ambient⟩,c.fields.data⟩,c.year,c.month,c.day,c.limit⟩

theorem dayRangeScope (e : Loaded load a) :
    Scoped os.profile a.b (dayRangeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 305) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 308) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.X86_64
