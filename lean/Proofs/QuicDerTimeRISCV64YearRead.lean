import Proofs.QuicDerTimeRISCV64Compare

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

structure YearReg (a : Invocation) (s : RAMMachine) (n : Nat) (y : Address) (off : Nat) : Prop where
  fields : FieldsAt a s n off
  tag : HasWord s 21 (BitVec.ofNat 64 a.input.tag.toNat)
  year : HasWord s 18 (y)

variable {n : Nat} {y : Address}

def yearReadLog (b : Buffers) : List Event :=
  [⟨b.entry + 164,4,[(.read,frameBase b+128,8)]⟩]

theorem yearRead (e : Loaded load a) (it : Iteration a s n 6 164) :
    ∃ t, Runs a (yearReadLog a.b) s t ∧ YearReg a t n (value a.input n 0) 166 := by
  have addr : frameBase a.b + 128 = a.b.field .linuxRV 0 := (fieldPlace a 0).symm
  have h : FieldsAt a s n 164 := ⟨⟨it.pc,it.frame,it.stack,it.bank,it.cursor.out⟩,it.parsed⟩
  have p : At (a := a) load s 164 := ⟨by rw [←e.link.current];exact it.pc,it.frame.1⟩
  obtain ⟨r,f⟩ := one_load8 e p (by decide) (src := 2) (dst := 18)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ it.stack 128 rfl
    _ addr (fieldReadable e 0 (by decide)) (.inl (by simp [xreg,duringCall]))
  rw [h.read e 0 (by decide)] at r f
  let t := regStep load.actualEntry 164 s 18 (value a.input n 0)
  change At (a := a) load t 166 at f
  simp only [observe,e.width,reg2 it.stack] at r
  refine ⟨t,?_,⟨⟨?_,it.frame.mem f.frame rfl,it.stack.regKeep (by decide),it.bank,
    it.cursor.out.regKeep (by decide)⟩,it.parsed⟩,it.cursor.tag.regKeep (by decide),word_set (validReg _ (by decide)) _⟩
  · unfold yearReadLog
    rw [e.link.current];exact r
  · rw [e.link.current];exact f.pc

theorem yearReadScope (e : Loaded load a) :
    Scoped .linuxRV a.b (yearReadLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  have addr : frameBase a.b + 128 = a.b.field .linuxRV 0 := (fieldPlace a 0).symm
  have rd : inside (a.b.stack .linuxRV) (frameBase a.b + 128) 8 := by
    rw [addr];exact g.fieldInside (by decide)
  refine Scoped.cons (g.observed (d := 164) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b + 128,8) from .inr (.inr rd)))) ?_
  exact Scoped.empty

end Quic.DerTime.RISCV64
