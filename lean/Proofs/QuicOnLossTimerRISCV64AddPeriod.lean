import Proofs.QuicOnLossTimerRISCV64PeriodWalk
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

open Quic.SetLossTimer (deadline latest)
variable {v w : Address}

def sentAt (a : Invocation) (q : Space) :=
  ((timers a.b (original a)).recovery.space q).lastSent

structure SumState (a : Invocation) (pc : Nat) (v : Address) (s t : RAMMachine) : Prop where
  ready : Ready a t pc
  keeps : Across s t
  value : HasWord t 5 (v)

def addPeriodLog (p : Buffers) (q : Space) : List Event :=
  [⟨p.entry + 192, 4, [(.read, spaceBase p.connection q + 64,8)]⟩,
   ⟨p.entry + 196, 4, []⟩,
   ⟨p.entry + 198, 4, []⟩]

theorem addPeriodScope (e : Loaded load a) (q : Space) :
    Scoped .linuxRV a.b (addPeriodLog a.b q) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  have h : View a.b (original a) (original a) := fun _ _ => rfl
  refine Scoped.cons (g.observed (d := 192) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, spaceBase a.b.connection q + 64,8) from (h.field g q (off := 64) (by decide) (by decide)).scope))) ?_
  refine Scoped.cons (g.observed (d := 196) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 198) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem addPeriod (e : Loaded load a) (c : Ready a s 192)
    (dur : HasWord s 10 (w))
    (src : HasWord s 21 (spaceBase a.b.connection q)) :
    ∃ z, Runs a (addPeriodLog a.b q) s z ∧
      SumState a (if (sentAt a q+w).toNat < w.toNat then 208 else 202) (sentAt a q+w) s z := by
  have f := c.view.field e.geometry q (off := 64) (by decide) (by decide)
  have p75 := c.here
  rw [e.caller] at p75
  have x75 : HasWord s 21 (spaceBase a.b.connection q) := src
  have val75 : mappedBytes (mapping a s) (spaceBase a.b.connection q + 64) 8 = (sentAt a q) :=
    (mappedWord (m := bytes a s) f.fit rfl).trans f.value
  obtain ⟨r75,p76⟩ := one_load8 e p75 (by decide) (src := 21) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x75 64 rfl
    (spaceBase a.b.connection q + 64) rfl ⟨by decide,f.align,f.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val75] at r75 p76
  have see75 : reg s .x21 = spaceBase a.b.connection q := by
    have val : s.regs.get? .x21 = some (spaceBase a.b.connection q) := x75
    simp [reg,val]
  let u76 := regStep load.actualEntry 192 s 5 (sentAt a q)
  change At (a := a) load u76 196 at p76
  have lhs76 : HasWord u76 5 (sentAt a q) := word_set (n := 5) (validReg _ (by decide)) _
  have rhs76 : HasWord u76 10 (w) := (dur).regKeep (by decide)
  obtain ⟨r76,p77⟩ := one_add e p76 (by decide) (lhs := 5) (rhs := 10) (dst := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs76 rhs76 rfl
  let u77 := regStep load.actualEntry 196 u76 5 (sentAt a q + w)
  change At (a := a) load u77 198 at p77
  have br := one_bltu e p77 (by decide) (target := 208) (lhs := 5) (rhs := 10)
    (10) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (word_set (n := 5) (validReg _ (by decide)) _) (((dur).regKeep (by decide)).regKeep (by decide)) rfl (pc_relative _ _ rfl) rfl
  dsimp only at br
  simp only [decide_eq_true_eq] at br
  have path := r75.append (r76.append (br.1))
  simp only [observe,e.width,see75,List.cons_append,List.nil_append] at path
  refine ⟨if (sentAt a q+w).toNat < w.toNat then jumpStep load.actualEntry 198 u77 (address load.actualEntry 208)
    else skipStep load.actualEntry 198 u77,?_,⟨⟨(by rw [e.caller];exact br.2),(by split;exact (((c.sp).regKeep (by decide)).regKeep (by decide)).jump;exact (((c.sp).regKeep (by decide)).regKeep (by decide)).skip),
      (by split <;> exact c.bank),c.framed.mem br.2.frame (by split <;> rfl)⟩,
    (by split <;> exact c.view),(by split;exact (((c.state).regKeep (by decide)).regKeep (by decide)).jump;exact (((c.state).regKeep (by decide)).regKeep (by decide)).skip),(by split;exact (((c.conn).regKeep (by decide)).regKeep (by decide)).jump;exact (((c.conn).regKeep (by decide)).regKeep (by decide)).skip)⟩,?_,
    (by split;exact (word_set (n := 5) (validReg _ (by decide)) _).jump;exact (word_set (n := 5) (validReg _ (by decide)) _).skip)⟩
  · unfold addPeriodLog
    rw [e.entry];exact path
  · split <;> unfold Across u77 u76
    all_goals simp [jumpStep,skipStep,stage,regStep,xreg,read_put_other]

end Quic.OnLossTimer.RISCV64
