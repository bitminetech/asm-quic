import Proofs.QuicOnLossTimerRISCV64LossScan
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

def lossDecideLog (p : Buffers) : List Event :=
  [⟨p.entry + 70, 2, []⟩,
   ⟨p.entry + 72, 4, []⟩]

theorem lossDecideScope (e : Loaded load a) :
    Scoped .linuxRV a.b (lossDecideLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 70) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 72) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem lossDecide (e : Loaded load a) (scan : Scan a s 70 3 (earliest (times a))) :
    ∃ t, Runs a (lossDecideLog a.b) s t ∧
      Scan a t (if earliest (times a) = none then 122 else 76) 3 (earliest (times a)) := by
  have c := scan.ready
  have h := scan.lead
  have iff_none : low (times a) (earliest (times a)) = unset ↔ earliest (times a) = none := by
    cases eq : earliest (times a) with
    | none => simp [low]
    | some q => simp [low,(selected _ _ eq).1]
  have p31 := c.here
  rw [e.caller] at p31
  obtain ⟨r31,p32⟩ := one_addi e p31 (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (-1) rfl
  let u32 := regStep load.actualEntry 70 s 5 (-1)
  change At (a := a) load u32 72 at p32
  have rhs : HasWord u32 5 unset := word_set (validReg _ (by decide)) _
  have br := one_branch e p32 (by decide) (target := 122) (lhs := 19) (rhs := 5)
    .eq (50) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (h.minimum.regKeep (by decide)) (rhs) rfl (pc_relative _ _ rfl) rfl
  dsimp only at br
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,iff_none] at br
  have path := r31.append br.1
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨if earliest (times a) = none then jumpStep load.actualEntry 72 u32 (address load.actualEntry 122)
    else skipStep load.actualEntry 72 u32,?_,⟨⟨⟨(by rw [e.caller];exact br.2),(by split;exact ((c.sp).regKeep (by decide)).jump;exact ((c.sp).regKeep (by decide)).skip),
      (by split <;> exact c.bank),c.framed.mem br.2.frame (by split <;> rfl)⟩,
    (by split <;> exact c.view),(by split;exact ((c.state).regKeep (by decide)).jump;exact ((c.state).regKeep (by decide)).skip),(by split;exact ((c.conn).regKeep (by decide)).jump;exact ((c.conn).regKeep (by decide)).skip)⟩,⟨(by split;exact ((h.index).regKeep (by decide)).jump;exact ((h.index).regKeep (by decide)).skip),
    (by split;exact ((h.minimum).regKeep (by decide)).jump;exact ((h.minimum).regKeep (by decide)).skip),fun q eq => (by split;exact ((h.chosen q eq).regKeep (by decide)).jump;exact ((h.chosen q eq).regKeep (by decide)).skip)⟩⟩⟩
  unfold lossDecideLog
  rw [e.entry];exact path

variable {c : Children RAMMachine} {pack : SpaceLog → c.Log}

def startLog (pack : SpaceLog → c.Log) (a : Invocation) :=
  ((pushLog a.b ++ beginLog a.b).map Observation.step ++ lossScanLog (c := c) pack a) ++
    (lossDecideLog a.b).map Observation.step

theorem chooseBranch (e : Loaded load a) (env : SpaceEnv a) (links : SupportsSpace a c pack)
    (input : readLE (original a) a.b.request.toNat 8 = a.b.conn) :
    ∃ t, Walk a c (startLog (c := c) pack a) a.initial t ∧
      Scan a t (if earliest (times a) = none then 122 else 76) 3 (earliest (times a)) ∧ AcrossScan a.initial t := by
  obtain ⟨u,init,permits,started⟩ := enter e input
  obtain ⟨v,loop,checked,known⟩ := lossScan e env links started
  obtain ⟨w,go,final⟩ := lossDecide e checked
  exact ⟨w,((tracked init permits).append loop).append (tracked go (lossDecideScope e)),final,(scan_keeps init).chain (known.chain (scan_keeps go))⟩

end Quic.OnLossTimer.RISCV64
