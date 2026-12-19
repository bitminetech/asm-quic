import Proofs.QuicOnLossTimerRISCV64LossTake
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
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

def lossBumpLog (p : Buffers) : List Event :=
  [⟨p.entry + 62, 2, []⟩,
   ⟨p.entry + 64, 4, []⟩,
   ⟨p.entry + 66, 4, []⟩]

theorem lossBumpScope (e : Loaded load a) :
    Scoped .linuxRV a.b (lossBumpLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 62) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 64) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 66) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem lossBump (e : Loaded load a) (scan : Scan a s 62 i best) :
    ∃ t, Runs a (lossBumpLog a.b) s t ∧ Scan a t (if (i+1).toNat < (3 : Address).toNat then 34 else 70) (i+1) best := by
  have c := scan.ready
  have h := scan.lead
  have p28 := c.here
  rw [e.caller] at p28
  have lhs28 : HasWord s 18 (i) := h.index
  obtain ⟨r28,p29⟩ := one_addi e p28 (by decide) (src := 18) (dst := 18) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs28 1 rfl
  let u29 := regStep load.actualEntry 62 s 18 (i + 1)
  change At (a := a) load u29 64 at p29
  obtain ⟨r29,p30⟩ := one_addi e p29 (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (3) rfl
  let u30 := regStep load.actualEntry 64 u29 5 (3)
  change At (a := a) load u30 66 at p30
  have first : HasWord u30 18 (i+1) := (word_set (n := 18) (validReg _ (by decide)) _).regKeep (by decide)
  have last : HasWord u30 5 3 := word_set (n := 5) (validReg _ (by decide)) _
  have br := one_bltu e p30 (by decide) (target := 34) (lhs := 18) (rhs := 5)
    (-32) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (first) (last) rfl (pc_relative _ _ rfl) rfl
  dsimp only at br
  simp only [decide_eq_true_eq] at br
  have path := r28.append (r29.append br.1)
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨if (i+1).toNat < (3 : Address).toNat then jumpStep load.actualEntry 66 u30 (address load.actualEntry 34)
    else skipStep load.actualEntry 66 u30,?_,⟨⟨⟨(by rw [e.caller];exact br.2),(by split;exact (((c.sp).regKeep (by decide)).regKeep (by decide)).jump;exact (((c.sp).regKeep (by decide)).regKeep (by decide)).skip),
      (by split <;> exact c.bank),c.framed.mem br.2.frame (by split <;> rfl)⟩,
    (by split <;> exact c.view),(by split;exact (((c.state).regKeep (by decide)).regKeep (by decide)).jump;exact (((c.state).regKeep (by decide)).regKeep (by decide)).skip),(by split;exact (((c.conn).regKeep (by decide)).regKeep (by decide)).jump;exact (((c.conn).regKeep (by decide)).regKeep (by decide)).skip)⟩,⟨(by split;exact (first).jump;exact (first).skip),
    (by split;exact (((h.minimum).regKeep (by decide)).regKeep (by decide)).jump;exact (((h.minimum).regKeep (by decide)).regKeep (by decide)).skip),fun q eq => (by split;exact (((h.chosen q eq).regKeep (by decide)).regKeep (by decide)).jump;exact (((h.chosen q eq).regKeep (by decide)).regKeep (by decide)).skip)⟩⟩⟩
  unfold lossBumpLog
  rw [e.entry];exact path

end Quic.OnLossTimer.RISCV64
