import Proofs.QuicOnLossTimerRISCV64LossTest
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

def lossTakeLog (p : Buffers) : List Event :=
  [⟨p.entry + 58, 2, []⟩,
   ⟨p.entry + 60, 4, []⟩]

theorem lossTakeScope (e : Loaded load a) :
    Scoped .linuxRV a.b (lossTakeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 58) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 60) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem lossTake (e : Loaded load a) (c : Ready a s 58)
    (idx : HasWord s 18 (q.id)) (tmp : HasWord s 5 (times a q)) :
    ∃ t, Runs a (lossTakeLog a.b) s t ∧ Scan a t 62 q.id (some q) := by
  have p26 := c.here
  rw [e.caller] at p26
  have rhs26 : HasWord s 5 (times a q) := tmp
  obtain ⟨r26,p27⟩ := one_add e p26 (by decide) (lhs := 0) (rhs := 5) (dst := 19)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs26 rfl
  rw [show (0 : Address) + (times a q) = times a q from BitVec.zero_add _] at r26 p27
  let u27 := regStep load.actualEntry 58 s 19 (times a q)
  change At (a := a) load u27 60 at p27
  have rhs27 : HasWord u27 18 (q.id) := (idx).regKeep (by decide)
  obtain ⟨r27,p28⟩ := one_add e p27 (by decide) (lhs := 0) (rhs := 18) (dst := 20)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs27 rfl
  rw [show (0 : Address) + (q.id) = q.id from BitVec.zero_add _] at r27 p28
  let u28 := regStep load.actualEntry 60 u27 20 (q.id)
  change At (a := a) load u28 62 at p28
  have path := r26.append r27
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨u28,?_,⟨⟨⟨(by rw [e.caller];exact p28),((c.sp).regKeep (by decide)).regKeep (by decide),
      c.bank,c.framed.mem p28.frame rfl⟩,
    c.view,((c.state).regKeep (by decide)).regKeep (by decide),((c.conn).regKeep (by decide)).regKeep (by decide)⟩,
    ((idx).regKeep (by decide)).regKeep (by decide),(word_set (n := 19) (validReg _ (by decide)) _).regKeep (by decide),?_⟩⟩
  · unfold lossTakeLog
    rw [e.entry];exact path
  · rintro q' eq
    cases eq
    exact word_set (n := 20) (validReg _ (by decide)) _

def compareLog (p : Buffers) (atTime : Space → Address) (best : Option Space) (q : Space) :=
  if (low atTime best).toNat ≤ (atTime q).toNat then lossTestLog p q
  else lossTestLog p q ++ lossTakeLog p

theorem compareLoss {u : RAMMachine} (e : Loaded load a)
    (hit : Found a q.id 50 u s) (h : Leader a s q.id best) :
    ∃ t, Runs a (compareLog a.b (times a) best q) s t ∧
      Scoped .linuxRV a.b (compareLog a.b (times a) best q) ∧
      Scan a t 62 q.id (consider (times a) best q) := by
  obtain ⟨v,run,scan,tmp⟩ := lossTest e hit h
  unfold compareLog consider
  by_cases take : (low (times a) best).toNat ≤ (times a q).toNat
  · rw [if_pos take] at scan ⊢
    unfold low at take
    rw [if_neg (Nat.not_lt.mpr take)]
    exact ⟨v,run,lossTestScope e q,scan⟩
  · rw [if_neg take] at scan ⊢
    unfold low at take
    rw [if_pos (Nat.lt_of_not_ge take)]
    obtain ⟨t,step,sel⟩ := lossTake e scan.ready scan.lead.index tmp
    exact ⟨t,run.append step,(lossTestScope e q).append (lossTakeScope e),sel⟩

end Quic.OnLossTimer.RISCV64
