import Proofs.QuicCertExtsScope
import Proofs.QuicCertExtsDelivery
import Proofs.QuicCertExtsRISCV64Resumed
import Proofs.QuicCertExtsWorkspace
import Expected.QuicCertExtsRISCV64Machine

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

structure Live (a : Invocation) (s : RAMMachine) (off : Nat) : Prop where
  pc : s.regs.get? .PC = some (address a.b.entry off)
  frame : Framed a s
  stack : HasWord s 2 (frameBase a.b)
  bank : Bank a (bytes a s)
  out : HasWord s 21 a.b.output

structure Answer (a : Invocation) (s : RAMMachine) (r : Result) : Prop where
  active : Live a s 568
  flagWord : HasWord s 13 (flag r)
  loWord : HasWord s 14 (lo r)
  hiWord : HasWord s 15 (hi r)

def rejectLog (b : Buffers) : List Event :=
  [⟨b.entry + 562,2,[]⟩,
   ⟨b.entry + 564,4,[]⟩,
   ⟨b.entry + 566,2,[]⟩]

theorem rejectPath (e : Loaded load a) (h : Live a s 562) :
    ∃ t, Runs a (rejectLog a.b) s t ∧ Answer a t reject := by
  have p0 : At (a := a) load s 562 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  obtain ⟨r0,p1⟩ := one_addi e p0 (by decide) (src := 0) (dst := 13) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u1 := regStep load.actualEntry 562 s 13 0
  change At (a := a) load u1 564 at p1
  obtain ⟨r1,p2⟩ := one_addi e p1 (by decide) (src := 0) (dst := 14) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u2 := regStep load.actualEntry 564 u1 14 0
  change At (a := a) load u2 566 at p2
  obtain ⟨r2,p3⟩ := one_addi e p2 (by decide) (src := 0) (dst := 15) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u3 := regStep load.actualEntry 566 u2 15 0
  change At (a := a) load u3 568 at p3
  have run := r0.append (r1.append r2)
  simp only [observe,e.width,List.cons_append,List.nil_append] at run
  refine ⟨u3,?_,⟨?_,h.frame.mem p3.frame rfl,?_,h.bank,?_⟩,?_,?_,word_set (validReg _ (by decide)) _⟩
  · unfold rejectLog
    rw [e.link.current];exact run
  · rw [e.link.current];exact p3.pc
  · exact (((h.stack).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((h.out).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((word_set (n := 13) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)
  · exact (word_set (n := 14) (validReg _ (by decide)) _).regKeep (by decide)

theorem rejectScope (e : Loaded load a) :
    Scoped .linuxRV a.b (rejectLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 562) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 564) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 566) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.CertExts.RISCV64
