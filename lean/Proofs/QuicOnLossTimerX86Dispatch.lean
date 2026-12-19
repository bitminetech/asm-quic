import Proofs.QuicOnLossTimerX86LossScan
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

theorem equalWords (a b : Address) (f : Flags) :
    Cc.e.eval (Flags.sub .q a b f) = decide (a = b) := by
  have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,mask]
  bv_omega

def lossDecideLog (p : Buffers) : List Event :=
  [⟨p.entry + 82, 4, []⟩,
   ⟨p.entry + 86, 2, []⟩]

theorem lossDecideScope (e : Loaded load a) :
    Scoped os.profile a.b (lossDecideLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 82) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 86) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem lossDecide (e : Loaded load a) (eqBest : best = earliest (times a)) (scan : Scan a s 82 3 (best)) :
    ∃ t, Runs a (lossDecideLog a.b) s t ∧
      Scan a t (if best = none then 159 else 88) 3 (best) := by
  have c := scan.ready
  have h := scan.lead
  have iff_none : low (times a) (best) = unset ↔ best = none := by
    rw [eqBest]
    cases eq : earliest (times a) with
    | none => simp [low]
    | some q => simp [low,(selected _ _ eq).1]
  have p := c.here
  let u27 := op4983fcff s
  have r26 := site26 e p
  have p27 : At a u27 86 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r26
  simp only [observe,p.pc,List.cons_append,List.nil_append] at run
  have cond : Cc.e.eval u27.flags = decide (best = none) := by
    change Cc.e.eval (Flags.sub .q s.regs.r12 unset s.flags) = _
    rw [equalWords,h.minimum]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,iff_none]
  have r := site27 e p27
  let dest := a.b.entry + BitVec.ofNat 64 (if best = none then 159 else 88)
  let z := {u27 with rip := dest}
  have jump : op7447 u27 = z := by
    unfold op7447 z dest
    rw [cond,p27.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 86#64 + 2 + 71 = a.b.entry + BitVec.ofNat 64 159 := by bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 159 (by decide)];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  simp only [observe,p27.pc] at r
  exact ⟨z,run.append r,⟨⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.ambient⟩,c.view,c.state,c.conn⟩,h.index,h.minimum,h.chosen⟩⟩

variable {c : Children Cpu} {pack : SpaceLog → c.Log}

def startLog (pack : SpaceLog → c.Log) (a : Invocation os) :=
  ((pushLog a.b ++ beginLog a.b).map Observation.step ++ lossScanLog (c := c) pack a) ++
    (lossDecideLog a.b).map Observation.step

theorem chooseBranch (e : Loaded load a) (env : SpaceEnv a) (links : SupportsSpace a c pack)
    (input : readLE (original a) a.b.request.toNat 8 = a.b.conn) :
    ∃ t, Walk a c (startLog (c := c) pack a) a.initial t ∧
      Scan a t (if earliest (times a) = none then 159 else 88) 3 (earliest (times a)) := by
  obtain ⟨u,init,permits,started⟩ := enter e input
  obtain ⟨v,loop,checked⟩ := lossScan e env links started
  obtain ⟨w,go,final⟩ := lossDecide e rfl checked
  exact ⟨w,((tracked init permits).append loop).append (tracked go (lossDecideScope e)),final⟩

end Quic.OnLossTimer.X86_64
