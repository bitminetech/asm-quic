import Proofs.QuicDerTimeDays
import Proofs.QuicDerTimeRISCV64Arithmetic

noncomputable section
namespace Quic.DerTime.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {n : Nat}

structure Limited (a : Invocation) (s : RAMMachine) (n off : Nat) : Prop where
  fields : FieldsAt a s n off
  year : HasWord s 18 (yearWord a.input n)
  month : HasWord s 19 ((value a.input n 1))
  day : HasWord s 20 ((value a.input n 2))
  limit : HasWord s 5 ((dayWord a.input n))

theorem Limited.date {off : Nat} (c : Limited a s n off) : DateReg a s n off :=
  ⟨c.fields,c.year,c.month,c.day⟩

def dayRangeLog (b : Buffers) : List Event :=
  [⟨b.entry + 266,4,[]⟩]

theorem dayRange (e : Loaded load a) (c : Limited a s n 266) :
    ∃ t, Runs a (dayRangeLog a.b) s t ∧ Limited a t n (if (dayWord a.input n).toNat < (value a.input n 2).toNat then 440 else 270) := by
  have h := c.fields.live
  have p : At (a := a) load s 266 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  obtain ⟨q,f⟩ := one_bltu e p (by decide) (lhs := 5) (rhs := 20) (target := 440)
    174 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    c.limit c.day rfl (pc_relative _ _ rfl) (by decide)
  have cond : decide ((dayWord a.input n).toNat < (value a.input n 2).toNat) = decide ((dayWord a.input n).toNat < (value a.input n 2).toNat) := by rfl
  simp only [Quic.HeapFree.RISCV64.Condition.holds,cond,decide_eq_true_eq] at q f
  have path := q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (dayRangeLog a.b) s (if (dayWord a.input n).toNat < (value a.input n 2).toNat then
      jumpStep load.actualEntry 266 s (address load.actualEntry 440) else skipStep load.actualEntry 266 s) := by
    unfold dayRangeLog
    rw [e.link.current]
    exact path
  by_cases take : (dayWord a.input n).toNat < (value a.input n 2).toNat
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    refine ⟨_,full,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,c.fields.data⟩,?_,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact jump_keeps (h.stack) (by decide) (by decide)
    · exact jump_keeps (h.out) (by decide) (by decide)
    · exact jump_keeps (c.year) (by decide) (by decide)
    · exact jump_keeps (c.month) (by decide) (by decide)
    · exact jump_keeps (c.day) (by decide) (by decide)
    · exact jump_keeps (c.limit) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    refine ⟨_,full,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,c.fields.data⟩,?_,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact skip_keeps (h.stack) (by decide) (by decide)
    · exact skip_keeps (h.out) (by decide) (by decide)
    · exact skip_keeps (c.year) (by decide) (by decide)
    · exact skip_keeps (c.month) (by decide) (by decide)
    · exact skip_keeps (c.day) (by decide) (by decide)
    · exact skip_keeps (c.limit) (by decide) (by decide)

theorem dayRangeScope (e : Loaded load a) :
    Scoped .linuxRV a.b (dayRangeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 266) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.RISCV64
