import Proofs.QuicDerTimeDelivery
import Proofs.QuicDerTimeRISCV64Enter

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

structure Answer (a : Invocation) (s : RAMMachine) (r : Result) : Prop where
  active : Live a s 444
  valid : HasWord s 5 r.valid
  seconds : HasWord s 10 r.seconds

def rejectLog (b : Buffers) : List Event :=
  [⟨b.entry + 440,4,[]⟩,
   ⟨b.entry + 442,2,[]⟩]

theorem rejectPath (e : Loaded load a) (h : Live a s 440) :
    ∃ t, Runs a (rejectLog a.b) s t ∧ Answer a t reject := by
  have p : At (a := a) load s 440 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  obtain ⟨r0,p1⟩ := one_addi e p (by decide) (src := 0) (dst := 5) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u1 := regStep load.actualEntry 440 s 5 0
  change At (a := a) load u1 442 at p1
  obtain ⟨r1,p2⟩ := one_addi e p1 (by decide) (src := 0) (dst := 10) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u2 := regStep load.actualEntry 442 u1 10 0
  change At (a := a) load u2 444 at p2
  have run := r0.append r1
  simp only [observe,e.width,List.cons_append,List.nil_append] at run
  refine ⟨u2,?_,⟨?_,h.frame.mem p2.frame rfl,?_,h.bank,?_⟩,?_,word_set (validReg _ (by decide)) _⟩
  · unfold rejectLog
    rw [e.link.current];exact run
  · rw [e.link.current];exact p2.pc
  · exact (h.stack.regKeep (by decide)).regKeep (by decide)
  · exact (h.out.regKeep (by decide)).regKeep (by decide)
  · exact (word_set (n := 5) (validReg _ (by decide)) _).regKeep (by decide)

theorem rejectScope (e : Loaded load a) :
    Scoped .linuxRV a.b (rejectLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 440) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 442) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.DerTime.RISCV64
