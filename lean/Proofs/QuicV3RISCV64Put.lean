import Proofs.QuicV3RISCV64More

noncomputable section
namespace Quic.V3.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs Agrees)
open Quic.SetLossTimer.RFC9002 (Prefix First)
open Quic.StreamLoss.RVBody (executeBody Site)
set_option maxRecDepth 23000
set_option maxHeartbeats 2200000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}

set_option linter.unusedSimpArgs false
variable {vs : List Address} {i k j : Nat}

open Quic.CloseTimer.RISCV64 (wordRegs run_store_word)

def stored (c : Call) (s : RAMMachine) (j off : Nat) (v : Address) :=
  setReg (patchWord (phase c s off) (c.g.physical (c.g.d.a.slot j)) v) .PC (atByte c.g.d.a.entry off)

theorem slotAligned (c : Call) (j : Nat) (lt : j < 4) : (c.g.d.a.slot j).toNat % 8 = 0 := by
  have size : c.g.d.a.output.toNat + 32 ≤ 2^64 := c.g.d.output
  have a := c.g.d.aligned.2.2.1
  rw [Args.slot,disp (by omega)]
  omega

theorem putField (h : Live c s vs) (lt : vs.length < 4)
    (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 68)) (out : s.regs.get? .x12 = some (c.g.d.a.slot vs.length))
    {v : Address} (src : s.regs.get? .x15 = some (v)) :
    let t := stored c s vs.length 70 v
    Route c s [putWord c.g.d.a 68 vs.length] t ∧ Live c t (vs ++ [v]) ∧ t.regs.get? .PC = some (atByte c.g.d.a.entry 70) := by
  have ok : CanWrite c.g.d.a (c.g.d.a.slot vs.length) 8 := ⟨rfl,_,lt,rfl⟩
  let q := phase c s 70
  let a := c.g.d.a.slot vs.length
  have grant := h.kept.phaseAt 70
  have got : q.regs.get? .x12 = some a := (read_put_other _ _ _ _ (by decide)).trans out
  have rd : (rX_bits (.Regidx 15)).run q = .ok v q := by
    have val : q.regs.get? .x15 = some v := (read_put_other _ _ _ _ (by decide)).trans src
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x15 _ val]
  have k := grant.patch a v ok (slotCells c.g.d lt)
  refine ⟨tick (i := 68) (t := patchWord q (c.g.physical a) v) 21
    (by decide) rfl (by decide) pc h.kept.st 70 (by decide +kernel) _ ?_
    (fun _ _ bad => by cases bad) ?_ ?_ ?_,
    ⟨k.set .PC _ (by simp [scratch]),publish (s := s) h.written lt v⟩,read_put _ _ _⟩
  · change (atByte c.g.d.a.entry 68,none,some ((s.regs.get? .x12).getD 0,8)) = _
    rw [out];rfl
  · intro x n eq
    change some (a,8) = some (x,n) at eq
    cases eq;exact ok
  · exact run_store_word (.Regidx 15) 0 (c.grants.stores _ grant.st a ok)
      (slotAligned c _ lt) (.Regidx 12) (base := a)
      (by simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg];exact run_read _ .x12 _ got)
      (BitVec.add_zero _) rd
  · rw [wordRegs];exact read_put _ _ _

theorem putCursor (h : Live c s vs) (lt : vs.length < 4)
    (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 78)) (out : s.regs.get? .x12 = some (c.g.d.a.slot vs.length))
    {v : Address} (src : s.regs.get? .x5 = some (v)) :
    let t := stored c s vs.length 82 v
    Route c s [putWord c.g.d.a 78 vs.length] t ∧ Live c t (vs ++ [v]) ∧ t.regs.get? .PC = some (atByte c.g.d.a.entry 82) := by
  have ok : CanWrite c.g.d.a (c.g.d.a.slot vs.length) 8 := ⟨rfl,_,lt,rfl⟩
  let q := phase c s 82
  let a := c.g.d.a.slot vs.length
  have grant := h.kept.phaseAt 82
  have got : q.regs.get? .x12 = some a := (read_put_other _ _ _ _ (by decide)).trans out
  have rd : (rX_bits (.Regidx 5)).run q = .ok v q := by
    have val : q.regs.get? .x5 = some v := (read_put_other _ _ _ _ (by decide)).trans src
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ val]
  have k := grant.patch a v ok (slotCells c.g.d lt)
  refine ⟨tick (i := 78) (t := patchWord q (c.g.physical a) v) 25
    (by decide) rfl (by decide) pc h.kept.st 82 (by decide +kernel) _ ?_
    (fun _ _ bad => by cases bad) ?_ ?_ ?_,
    ⟨k.set .PC _ (by simp [scratch]),publish (s := s) h.written lt v⟩,read_put _ _ _⟩
  · change (atByte c.g.d.a.entry 78,none,some ((s.regs.get? .x12).getD 0,8)) = _
    rw [out];rfl
  · intro x n eq
    change some (a,8) = some (x,n) at eq
    cases eq;exact ok
  · exact run_store_word (.Regidx 5) 0 (c.grants.stores _ grant.st a ok)
      (slotAligned c _ lt) (.Regidx 12) (base := a)
      (by simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg];exact run_read _ .x12 _ got)
      (BitVec.add_zero _) rd
  · rw [wordRegs];exact read_put _ _ _

theorem finish (h : Ready c s vs 0 i) :
    ∃ t, Route c s (blocks c.g.d.a).finish t ∧ ReturnedWith withRegisters c t 0 ∧
      Published c.g.d.a (wordsAt c t) (vs ++ [num i]) := by
  have len : vs.length = 3 := h.len
  obtain ⟨path,l,pc⟩ := putCursor h.toLive (by omega) h.pc h.output h.pos
  obtain ⟨t,last,out,values⟩ := success l pc
  have step := path.append last
  rw [len] at step
  exact ⟨t,step,out,values⟩

end Quic.V3.RVBody
