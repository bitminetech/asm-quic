import Proofs.QuicOnLossTimerRISCV64Flag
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

def appProbeLog (p : Buffers) : List Event :=
  [⟨p.entry + 302, 2, []⟩,
   ⟨p.entry + 304, 4, []⟩]

theorem appProbeScope (e : Loaded load a) :
    Scoped .linuxRV a.b (appProbeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 302) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 304) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem appProbe {m : Bytes} (e : Loaded load a) (h : Pending a q 302 m s) :
    ∃ t, Runs a (appProbeLog a.b) s t ∧
      Pending a q (if q = .application then 332 else 308) m t := by
  have c := h.current
  simp only [← id_application q]
  have p114 := c.here
  rw [e.caller] at p114
  obtain ⟨r114,p115⟩ := one_addi e p114 (by decide) (src := 0) (dst := 6)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (2) rfl
  let u115 := regStep load.actualEntry 302 s 6 (2)
  change At (a := a) load u115 304 at p115
  have rhs : HasWord u115 6 2 := word_set (n := 6) (validReg _ (by decide)) _
  have br := one_branch e p115 (by decide) (target := 332) (lhs := 20) (rhs := 6)
    .eq (28) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) ((h.index).regKeep (by decide)) (rhs) rfl (pc_relative _ _ rfl) rfl
  dsimp only at br
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  have path := r114.append br.1
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨if q.id = 2 then jumpStep load.actualEntry 304 u115 (address load.actualEntry 332)
    else skipStep load.actualEntry 304 u115,?_,⟨⟨(by rw [e.caller];exact br.2),(by split;exact ((c.sp).regKeep (by decide)).jump;exact ((c.sp).regKeep (by decide)).skip),
      (by split <;> exact c.bank),c.framed.mem br.2.frame (by split <;> rfl)⟩,
    (by split <;> exact c.view),(by split;exact ((c.state).regKeep (by decide)).jump;exact ((c.state).regKeep (by decide)).skip),(by split;exact ((c.conn).regKeep (by decide)).jump;exact ((c.conn).regKeep (by decide)).skip)⟩,
    (by split;exact ((h.index).regKeep (by decide)).jump;exact ((h.index).regKeep (by decide)).skip),(by split;exact ((h.saved).regKeep (by decide)).jump;exact ((h.saved).regKeep (by decide)).skip)⟩
  unfold appProbeLog
  rw [e.entry];exact path

def postLog (p : Buffers) (q : Space) :=
  (focusLog p ++ setFlagLog p q) ++ appProbeLog p

theorem post (e : Loaded load a) (c : Ready a s 288)
    (ptr : HasWord s 10 (spaceBase a.b.connection q))
    (idx : HasWord s 20 (q.id)) :
    ∃ t, Runs a (postLog a.b q) s t ∧ Scoped .linuxRV a.b (postLog a.b q) ∧
      Pending a q (if q = .application then 332 else 308) (posted a.b (original a) q) t := by
  obtain ⟨u,look,atSpace⟩ := focus (q := q) e c ptr idx
  obtain ⟨v,store,flag⟩ := setFlag e atSpace
  obtain ⟨t,run,pending⟩ := appProbe e flag
  exact ⟨t,(look.append store).append run,
    ((focusScope e).append (setFlagScope e q)).append (appProbeScope e),pending⟩

end Quic.OnLossTimer.RISCV64
