import Proofs.QuicCrxCompactRISCV64ScanCounter

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def nextReads (l : Load .linuxRV) (s : Guest) (n : Nat) : List Observation :=
  [plain l.actualEntry 68, readAt l.actualEntry 72 (slot l s (n+1)) 8, plain l.actualEntry 76]

structure Comparing (c : Cursor l s i) (n left : Nat) : Prop extends AtEnd c (highWord l s n) where
  pointer : G.a6.get c.cpu = slot l s (n+1)
  counter : G.a7.get c.cpu = BitVec.ofNat 64 left
  low : G.t0.get c.cpu = lowWord l s (n+1)

def tooClose (l : Load .linuxRV) (s : Guest) (n : Nat) :=
  (lowWord l s (n+1)).toNat ≤ (highWord l s n).toNat

instance (l : Load .linuxRV) (s : Guest) (n : Nat) : Decidable (tooClose l s n) := by
  unfold tooClose
  infer_instance

theorem nextLow (entry : Entered machine l s) (c : Cursor l s 68) (h : Scan c n left)
    (room : n+1 < 4) :
    ∃ t : Cursor l s (if tooClose l s n then 300 else 80),
      Executes l s (nextReads l s n) c.cpu t.cpu ∧ Comparing t n left := by
  let d := c.write .a6 (slot l s (n+1))
  let e := d.write .t0 (lowWord l s (n+1))
  have a : Executes l s [plain l.actualEntry 68] c.cpu d.cpu := by
    have x := c.addi entry (by decide +kernel) (some .a6) .a6 16 rfl
    change Executes l s [plain l.actualEntry 68] c.cpu
      (c.write .a6 (offset (G.a6.get c.cpu) 16)).cpu at x
    rw [h.pointer,slot,← slotSucc] at x
    exact x
  have ptr : G.a6.get d.cpu = slot l s (n+1) := c.getWriteSelf _ _
  have b := d.loadWord entry (by decide +kernel) .a6 .t0 0 (slot l s (n+1))
    (by rw [ptr]; exact BitVec.add_zero _) (lowMetadata entry _ room) rfl
  rw [show liveByte s d.cpu = liveByte s s.machine from h.live] at b
  let dest := if tooClose l s n then 300 else 80
  have guard := e.branchAt entry (by decide +kernel) 300 (by decide) (some .a5) (some .t0) 224 .BGEU
    (.inl rfl) (by change l.actualEntry + 76#64 + 224#64 = l.actualEntry + 300#64; bv_omega) rfl
    dest (by simp (config := {decide := true}) only [srcValue,branchCond,e,d,Cursor.getWriteSelf,
      Cursor.getWriteOther,h.high,decide_eq_true_eq,dest,tooClose]; rfl)
  refine ⟨e.jump dest,chainAppend a (chainAppend b guard),⟨⟨⟨h.unchanged,?_,?_,?_,?_,?_⟩,?_⟩,?_,?_,?_⟩⟩
  all_goals
    simp (config := {decide := true}) only [Cursor.jumpReg,e,d,Cursor.getWriteSelf,Cursor.getWriteOther,
      h.space,h.block,h.count,h.base,h.taken,h.high,h.counter]

def nextHighReads (l : Load .linuxRV) (s : Guest) (n : Nat) : List Observation :=
  [readAt l.actualEntry 80 (offset (slot l s (n+1)) 8) 8, plain l.actualEntry 84]

theorem nextHigh (entry : Entered machine l s) (c : Cursor l s 80) (h : Comparing c n left)
    (room : n+1 < 4) :
    ∃ t : Cursor l s (if (lowWord l s (n+1)).toNat < (highWord l s (n+1)).toNat then 60 else 88),
      Executes l s (nextHighReads l s n) c.cpu t.cpu ∧ Scan t (n+1) left := by
  let d := c.write .a5 (highWord l s (n+1))
  have a := c.loadWord entry (by decide +kernel) .a6 .a5 8 (offset (slot l s (n+1)) 8)
    (by rw [h.pointer]; rfl) (highMetadata entry _ room) rfl
  rw [h.live] at a
  let next := if (lowWord l s (n+1)).toNat < (highWord l s (n+1)).toNat then 60 else 88
  have branch := d.branchAt entry (by decide +kernel) 60 (by decide) (some .t0) (some .a5) (-24) .BLTU
    (.inr (.inl rfl)) (by change l.actualEntry + 84#64 + (-24#64) = l.actualEntry + 60#64; bv_omega) rfl
    next (by simp (config := {decide := true}) only [srcValue,branchCond,d,Cursor.getWriteSelf,
      Cursor.getWriteOther,h.low,decide_eq_true_eq,next])
  refine ⟨d.jump next,chainAppend a branch,⟨⟨⟨h.unchanged,?_,?_,?_,?_,?_⟩,?_⟩,?_,?_⟩⟩
  all_goals
    simp (config := {decide := true}) only [Cursor.jumpReg,d,Cursor.getWriteSelf,Cursor.getWriteOther,
      h.space,h.block,h.count,h.base,h.taken,h.pointer,h.counter]

end Quic.CrxCompact.RISCV64
