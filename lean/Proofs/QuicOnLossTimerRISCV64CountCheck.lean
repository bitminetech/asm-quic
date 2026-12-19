import Proofs.QuicOnLossTimerRISCV64UnackedWalk
import Proofs.QuicOnLossTimerCounter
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

variable {r : SentRing}

def countCheckLog (p : Buffers) : List Event :=
  [⟨p.entry + 332, 4, []⟩,
   ⟨p.entry + 336, 4, [(.read, backoffAddr p,8)]⟩,
   ⟨p.entry + 340, 4, []⟩,
   ⟨p.entry + 342, 4, []⟩]

theorem countCheckScope (e : Loaded load a) :
    Scoped .linuxRV a.b (countCheckLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 332) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 336) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, backoffAddr a.b,8) from .inr (.inl g.backoff)))) ?_
  refine Scoped.cons (g.observed (d := 340) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 342) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem countCheck (e : Loaded load a)
    (c : Updated a s 332 (rewound a.b (original a) q r)) :
    ∃ t, Runs a (countCheckLog a.b) s t ∧
      Updated a t (if oldCount a.b (original a) = unset then 354 else 346) (rewound a.b (original a) q r) ∧ HasWord t 5 (oldCount a.b (original a) + 1) := by
  have g := e.geometry
  have w := c.view.counter g
  have p125 := c.here
  rw [e.caller] at p125
  have lhs125 : HasWord s 9 (a.b.connection) := c.conn
  obtain ⟨r125,p126⟩ := one_addi e p125 (by decide) (src := 9) (dst := 31) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs125 2047 rfl
  let u126 := regStep load.actualEntry 332 s 31 (a.b.connection + 2047)
  change At (a := a) load u126 336 at p126
  have x126 : HasWord u126 31 (a.b.connection + 2047) := word_set (n := 31) (validReg _ (by decide)) _
  have val126 : mappedBytes (mapping a u126) (backoffAddr a.b) 8 = (oldCount a.b (original a)) :=
    (mappedWord (m := bytes a s) w.fit rfl).trans w.value
  obtain ⟨r126,p127⟩ := one_load8 e p126 (by decide) (src := 31) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x126 249 rfl
    (backoffAddr a.b) (by rw [BitVec.add_assoc];rfl) ⟨by decide,w.align,w.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val126] at r126 p127
  have see126 : reg u126 .x31 = a.b.connection + 2047 := by
    have val : u126.regs.get? .x31 = some (a.b.connection + 2047) := x126
    simp [reg,val]
  let u127 := regStep load.actualEntry 336 u126 5 (oldCount a.b (original a))
  change At (a := a) load u127 340 at p127
  have lhs127 : HasWord u127 5 (oldCount a.b (original a)) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r127,p128⟩ := one_addi e p127 (by decide) (src := 5) (dst := 5) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs127 1 rfl
  let u128 := regStep load.actualEntry 340 u127 5 (oldCount a.b (original a) + 1)
  change At (a := a) load u128 342 at p128
  have br := one_branch e p128 (by decide) (target := 354) (lhs := 5) (rhs := 0)
    .eq (12) _ _ (.inr (validReg _ (by decide))) (.inl rfl) (word_set (n := 5) (validReg _ (by decide)) _) (rfl) rfl (pc_relative _ _ rfl) rfl
  dsimp only at br
  have sat : (oldCount a.b (original a) + 1 = 0) ↔ (oldCount a.b (original a) = unset) := by
    unfold unset;bv_omega
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,sat] at br
  have path := r125.append (r126.append (r127.append br.1))
  simp only [observe,e.width,see126,BitVec.add_assoc,List.cons_append,List.nil_append] at path
  refine ⟨if oldCount a.b (original a) = unset then jumpStep load.actualEntry 342 u128 (address load.actualEntry 354)
    else skipStep load.actualEntry 342 u128,?_,⟨⟨(by rw [e.caller];exact br.2),(by split;exact ((((c.sp).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump;exact ((((c.sp).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip),
      (by split <;> exact c.bank),c.framed.mem br.2.frame (by split <;> rfl)⟩,
    (by split <;> exact c.view),(by split;exact ((((c.state).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump;exact ((((c.state).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip),(by split;exact ((((c.conn).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump;exact ((((c.conn).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip)⟩,
    (by split;exact (word_set (n := 5) (validReg _ (by decide)) _).jump;exact (word_set (n := 5) (validReg _ (by decide)) _).skip)⟩
  unfold countCheckLog
  rw [e.entry]
  exact path

end Quic.OnLossTimer.RISCV64
