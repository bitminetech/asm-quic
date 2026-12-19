import Proofs.QuicOnLossTimerRISCV64Compare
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

def lossTestLog (p : Buffers) (q : Space) : List Event :=
  [⟨p.entry + 50, 4, [(.read, spaceBase p.connection q + 56,8)]⟩,
   ⟨p.entry + 54, 4, []⟩]

theorem lossTestScope (e : Loaded load a) (q : Space) :
    Scoped .linuxRV a.b (lossTestLog a.b q) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  have h : View a.b (original a) (original a) := fun _ _ => rfl
  refine Scoped.cons (g.observed (d := 50) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, spaceBase a.b.connection q + 56,8) from (h.loss g q).scope))) ?_
  refine Scoped.cons (g.observed (d := 54) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem lossTest {u : RAMMachine} (e : Loaded load a)
    (hit : Found a q.id 50 u s) (h : Leader a s q.id best) :
    ∃ z, Runs a (lossTestLog a.b q) s z ∧
      Scan a z (if (low (times a) best).toNat ≤ (times a q).toNat then 62 else 58) q.id best ∧
      HasWord z 5 (times a q) := by
  have c := hit.ready
  have w := c.view.loss e.geometry q
  have p24 := c.here
  rw [e.caller] at p24
  have x24 : HasWord s 10 (spaceBase a.b.connection q) := hit.base
  have val24 : mappedBytes (mapping a s) (spaceBase a.b.connection q + 56) 8 = (times a q) :=
    (mappedWord (m := bytes a s) w.fit rfl).trans w.value
  obtain ⟨r24,p25⟩ := one_load8 e p24 (by decide) (src := 10) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x24 56 rfl
    (spaceBase a.b.connection q + 56) rfl ⟨by decide,w.align,w.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val24] at r24 p25
  have see24 : reg s .x10 = spaceBase a.b.connection q := by
    have val : s.regs.get? .x10 = some (spaceBase a.b.connection q) := x24
    simp [reg,val]
  let u25 := regStep load.actualEntry 50 s 5 (times a q)
  change At (a := a) load u25 54 at p25
  have br := one_branch e p25 (by decide) (target := 62) (lhs := 5) (rhs := 19)
    .ge (8) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (word_set (n := 5) (validReg _ (by decide)) _) ((h.minimum).regKeep (by decide)) rfl (pc_relative _ _ rfl) rfl
  dsimp only at br
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  have path := r24.append br.1
  simp only [observe,e.width,see24,List.cons_append,List.nil_append] at path
  refine ⟨if (low (times a) best).toNat ≤ (times a q).toNat then jumpStep load.actualEntry 54 u25 (address load.actualEntry 62)
    else skipStep load.actualEntry 54 u25,?_,⟨⟨⟨(by rw [e.caller];exact br.2),(by split;exact ((c.sp).regKeep (by decide)).jump;exact ((c.sp).regKeep (by decide)).skip),
      (by split <;> exact c.bank),c.framed.mem br.2.frame (by split <;> rfl)⟩,
    (by split <;> exact c.view),(by split;exact ((c.state).regKeep (by decide)).jump;exact ((c.state).regKeep (by decide)).skip),(by split;exact ((c.conn).regKeep (by decide)).jump;exact ((c.conn).regKeep (by decide)).skip)⟩,⟨(by split;exact ((h.index).regKeep (by decide)).jump;exact ((h.index).regKeep (by decide)).skip),
    (by split;exact ((h.minimum).regKeep (by decide)).jump;exact ((h.minimum).regKeep (by decide)).skip),fun q eq => (by split;exact ((h.chosen q eq).regKeep (by decide)).jump;exact ((h.chosen q eq).regKeep (by decide)).skip)⟩⟩,
    (by split;exact (word_set (n := 5) (validReg _ (by decide)) _).jump;exact (word_set (n := 5) (validReg _ (by decide)) _).skip)⟩
  unfold lossTestLog
  rw [e.entry];exact path

end Quic.OnLossTimer.RISCV64
