import Proofs.QuicDerTimeRISCV64DayLimit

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

def ordinaryLog (b : Buffers) : List Event :=
  [⟨b.entry + 222,4,[]⟩,
   ⟨b.entry + 226,4,[]⟩,
   ⟨b.entry + 230,4,[]⟩,
   ⟨b.entry + 234,2,[]⟩,
   ⟨b.entry + 236,4,[]⟩]

theorem ordinaryDays (e : Loaded load a) (c : DateReg a s n 222)
    (valid : ¬ 11 < (value a.input n 1 - 1#64).toNat)
    (ne : value a.input n 1 ≠ 2#64) :
    ∃ t, Runs a (ordinaryLog a.b) s t ∧ Limited a t n 266 := by
  obtain ⟨lo,hi⟩ := inMonth _ valid
  have eq := ordinary (yearWord a.input n).toNat (value a.input n 1) lo hi ne
  have h := c.fields.live
  have p74 : At (a := a) load s 222 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  have lhs74 : HasWord s 19 ((value a.input n 1)) := c.month
  obtain ⟨r74,p75⟩ := one_srli e p74 (by decide) (src := 19) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs74 (3) rfl
  let u75 := regStep load.actualEntry 222 s 5 ((value a.input n 1) >>> 3)
  change At (a := a) load u75 226 at p75
  have lhs75 : HasWord u75 5 ((value a.input n 1) >>> 3) := word_set (n := 5) (validReg _ (by decide)) _
  have rhs75 : HasWord u75 19 ((value a.input n 1)) := (c.month).regKeep (by decide)
  obtain ⟨r75,p76⟩ := one_xor e p75 (by decide) (lhs := 5) (rhs := 19) (dst := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs75 rhs75 rfl
  rw [BitVec.xor_comm] at r75 p76
  let u76 := regStep load.actualEntry 226 u75 5 ((value a.input n 1) ^^^ ((value a.input n 1) >>> 3))
  change At (a := a) load u76 230 at p76
  have lhs76 : HasWord u76 5 ((value a.input n 1) ^^^ ((value a.input n 1) >>> 3)) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r76,p77⟩ := one_andi e p76 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs76 (1) rfl
  let u77 := regStep load.actualEntry 230 u76 5 (((value a.input n 1) ^^^ ((value a.input n 1) >>> 3)) &&& 1#64)
  change At (a := a) load u77 234 at p77
  have lhs77 : HasWord u77 5 (((value a.input n 1) ^^^ ((value a.input n 1) >>> 3)) &&& 1#64) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r77,p78⟩ := one_addi e p77 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs77 (30) rfl
  rw [show sign_extend (m := 64) (30 : BitVec 12) = 30 by rfl,eq] at r77 p78
  let u78 := regStep load.actualEntry 234 u77 5 (dayWord a.input n)
  change At (a := a) load u78 236 at p78
  obtain ⟨b,f⟩ := one_jal e p78 (dest := 266) (by decide) 30 rfl (pc_relative _ _ rfl) (by decide)
  have path := r74.append (r75.append (r76.append (r77.append (b))))
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨jumpStep load.actualEntry 236 u78 (address load.actualEntry 266),?_,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,c.fields.data⟩,?_ ,?_ ,?_ ,?_ ⟩
  · unfold ordinaryLog
    rw [e.link.current];exact path
  · rw [e.link.current];exact f.pc
  · exact jump_keeps (((((h.stack).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
  · exact jump_keeps (((((h.out).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
  · exact jump_keeps (((((c.year).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
  · exact jump_keeps (((((c.month).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
  · exact jump_keeps (((((c.day).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
  · exact jump_keeps (word_set (n := 5) (validReg _ (by decide)) _) (by decide) (by decide)

theorem ordinaryScope (e : Loaded load a) :
    Scoped .linuxRV a.b (ordinaryLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 222) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 226) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 230) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 234) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 236) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.RISCV64
