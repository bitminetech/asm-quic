import Proofs.QuicOnLossTimerRISCV64ProbeTest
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

def probeTakeLog (p : Buffers) : List Event :=
  [⟨p.entry + 214, 2, []⟩,
   ⟨p.entry + 216, 4, []⟩]

theorem probeTakeScope (e : Loaded load a) :
    Scoped .linuxRV a.b (probeTakeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 214) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 216) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem probeTake (e : Loaded load a) (c : Ready a s 214)
    (idx : HasWord s 18 (q.id)) (tmp : HasWord s 5 (f q)) :
    ∃ t, Runs a (probeTakeLog a.b) s t ∧ ProbeScan a f t 218 q.id (some q) := by
  have p82 := c.here
  rw [e.caller] at p82
  have rhs82 : HasWord s 5 (f q) := tmp
  obtain ⟨r82,p83⟩ := one_add e p82 (by decide) (lhs := 0) (rhs := 5) (dst := 19)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs82 rfl
  rw [show (0 : Address) + (f q) = f q from BitVec.zero_add _] at r82 p83
  let u83 := regStep load.actualEntry 214 s 19 (f q)
  change At (a := a) load u83 216 at p83
  have rhs83 : HasWord u83 18 (q.id) := (idx).regKeep (by decide)
  obtain ⟨r83,p84⟩ := one_add e p83 (by decide) (lhs := 0) (rhs := 18) (dst := 20)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs83 rfl
  rw [show (0 : Address) + (q.id) = q.id from BitVec.zero_add _] at r83 p84
  let u84 := regStep load.actualEntry 216 u83 20 (q.id)
  change At (a := a) load u84 218 at p84
  have path := r82.append r83
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨u84,?_,⟨⟨⟨(by rw [e.caller];exact p84),((c.sp).regKeep (by decide)).regKeep (by decide),
      c.bank,c.framed.mem p84.frame rfl⟩,
    c.view,((c.state).regKeep (by decide)).regKeep (by decide),((c.conn).regKeep (by decide)).regKeep (by decide)⟩,
    ((idx).regKeep (by decide)).regKeep (by decide),(word_set (n := 19) (validReg _ (by decide)) _).regKeep (by decide),?_⟩⟩
  · unfold probeTakeLog
    rw [e.entry];exact path
  · exact word_set (n := 20) (validReg _ (by decide)) _

def pickProbeLog (p : Buffers) (atTime : Space → Address) (best : Option Space) (q : Space) :=
  if (low atTime best).toNat ≤ (atTime q).toNat then probeTestLog p
  else probeTestLog p ++ probeTakeLog p

theorem compareProbe (e : Loaded load a)
    (c : Ready a s 210) (h : ProbeLeader f s q.id best)
    (val : HasWord s 5 (f q)) :
    ∃ t, Runs a (pickProbeLog a.b f best q) s t ∧
      Scoped .linuxRV a.b (pickProbeLog a.b f best q) ∧
      ProbeScan a f t 218 q.id (consider f best q) := by
  obtain ⟨v,run,scan,tmp⟩ := probeTest (f := f) (q := q) e c h val
  unfold pickProbeLog consider
  by_cases take : (low f best).toNat ≤ (f q).toNat
  · rw [if_pos take] at scan ⊢
    unfold low at take
    rw [if_neg (Nat.not_lt.mpr take)]
    exact ⟨v,run,probeTestScope e,scan⟩
  · rw [if_neg take] at scan ⊢
    unfold low at take
    rw [if_pos (Nat.lt_of_not_ge take)]
    obtain ⟨t,step,sel⟩ := probeTake (f := f) (q := q) e scan.ready scan.lead.index tmp
    exact ⟨t,run.append step,(probeTestScope e).append (probeTakeScope e),sel⟩

end Quic.OnLossTimer.RISCV64
