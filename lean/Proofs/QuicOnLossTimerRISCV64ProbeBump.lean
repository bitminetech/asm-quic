import Proofs.QuicOnLossTimerRISCV64ProbeTake
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {f : Space → Address} {pc : Nat} {i : Address} {best : Option Space} {q : Space}

def probeBumpLog (p : Buffers) : List Event :=
  [⟨p.entry + 218, 2, []⟩,
   ⟨p.entry + 220, 4, []⟩,
   ⟨p.entry + 222, 4, []⟩]

theorem probeBumpScope (e : Loaded load a) :
    Scoped .linuxRV a.b (probeBumpLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 218) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 220) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 222) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem probeBump (e : Loaded load a) (scan : ProbeScan a f s 218 i best) :
    ∃ t, Runs a (probeBumpLog a.b) s t ∧ ProbeScan a f t (if (i+1).toNat < (3 : Address).toNat then 126 else 226) (i+1) best := by
  have c := scan.ready
  have h := scan.lead
  have p84 := c.here
  rw [e.caller] at p84
  have lhs84 : HasWord s 18 (i) := h.index
  obtain ⟨r84,p85⟩ := one_addi e p84 (by decide) (src := 18) (dst := 18) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs84 1 rfl
  let u85 := regStep load.actualEntry 218 s 18 (i + 1)
  change At (a := a) load u85 220 at p85
  obtain ⟨r85,p86⟩ := one_addi e p85 (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (3) rfl
  let u86 := regStep load.actualEntry 220 u85 5 (3)
  change At (a := a) load u86 222 at p86
  have first : HasWord u86 18 (i+1) := (word_set (n := 18) (validReg _ (by decide)) _).regKeep (by decide)
  have last : HasWord u86 5 3 := word_set (n := 5) (validReg _ (by decide)) _
  have br := one_bltu e p86 (by decide) (target := 126) (lhs := 18) (rhs := 5)
    (-96) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (first) (last) rfl (pc_relative _ _ rfl) rfl
  dsimp only at br
  simp only [decide_eq_true_eq] at br
  have path := r84.append (r85.append br.1)
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨if (i+1).toNat < (3 : Address).toNat then jumpStep load.actualEntry 222 u86 (address load.actualEntry 126)
    else skipStep load.actualEntry 222 u86,?_,⟨⟨⟨(by rw [e.caller];exact br.2),(by split;exact (((c.sp).regKeep (by decide)).regKeep (by decide)).jump;exact (((c.sp).regKeep (by decide)).regKeep (by decide)).skip),
      (by split <;> exact c.bank),c.framed.mem br.2.frame (by split <;> rfl)⟩,
    (by split <;> exact c.view),(by split;exact (((c.state).regKeep (by decide)).regKeep (by decide)).jump;exact (((c.state).regKeep (by decide)).regKeep (by decide)).skip),(by split;exact (((c.conn).regKeep (by decide)).regKeep (by decide)).jump;exact (((c.conn).regKeep (by decide)).regKeep (by decide)).skip)⟩,⟨(by split;exact (first).jump;exact (first).skip),
    (by split;exact (((h.minimum).regKeep (by decide)).regKeep (by decide)).jump;exact (((h.minimum).regKeep (by decide)).regKeep (by decide)).skip),(by split;exact (((h.chosen).regKeep (by decide)).regKeep (by decide)).jump;exact (((h.chosen).regKeep (by decide)).regKeep (by decide)).skip)⟩⟩⟩
  unfold probeBumpLog
  rw [e.entry];exact path

end Quic.OnLossTimer.RISCV64
