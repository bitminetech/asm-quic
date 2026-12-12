import Proofs.QuicAllocSlotARM64Block
import Proofs.QuicAllocSlotBounds

namespace Quic.AllocSlot.ARM64
open Arm64 Registered

def zeroWords (slot : Word) : Nat → Memory → Memory
  | 0, m => m
  | n+1, m => zeroWords slot n (m.write64 (slot + BitVec.ofNat 64 (8*(n+1))) 0)

def ClearGrants (p : Public) (slot : Word) (words : Nat) (m : Memory) : Prop :=
  ∀ j, 1 ≤ j → j ≤ words →
    let address := slot + BitVec.ofNat 64 (8*j)
    m.canWrite address 8 = true ∧ CodeApart p.entry address 8

def ClearFrame (s t : State) : Prop :=
  t.status = s.status ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧
    ∀ r, r ≠ 2#5 → t.regs.read r = s.regs.read r

theorem clearFrame_trans {s t u : State} (a : ClearFrame s t) (b : ClearFrame t u) :
    ClearFrame s u :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1,
   fun r h => (b.2.2.2 r h).trans (a.2.2.2 r h)⟩

theorem clearFrame_self (s : State) : ClearFrame s s := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

theorem clear_act (p : Public) (s : State) : ClearFrame s (clearState p.entry s) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro r h
  simp [clearState, State.setPState, State.setMem, State.setPC, State.writeReg64,
    RegFile.read, RegFile.write, h]

private theorem clearReg_preserved {s t : State} (h : ClearFrame s t) (r : BitVec 5) (hne : r ≠ 2#5) :
    reg t r = reg s r := by
  by_cases z : r = 31#5
  · subst r; rfl
  · simp [State.readReg64, z, h.2.2.2 r hne]

private theorem zeroTrace_recur (p : Public) (slot : Word) (n : Nat) :
    ((List.range (n+1)).reverse.flatMap (fun i => zeroTrace p slot (i+1))) =
      zeroTrace p slot (n+1) ++ ((List.range n).reverse.flatMap (fun i => zeroTrace p slot (i+1))) := by
  rw [List.range_succ, List.reverse_append, List.flatMap_append]
  rfl

theorem clearBody (p : Public) (s : State) (slot : Word) (n : Nat) (bound : n < 315)
    (im : HasImage p.entry s.mem) (live : s.status = .Running)
    (pc : s.pc = if n = 0 then p.entry + 72 else p.entry + 56)
    (regSlot : reg s 4 = slot) (remaining : reg s 2 = BitVec.ofNat 64 (8*(n+1)))
    (grants : ClearGrants p slot n s.mem) :
    ∃ t, Steps p.entry ((List.range n).reverse.flatMap (fun i => zeroTrace p slot (i+1))) s t ∧
      ClearFrame s t ∧ HasImage p.entry t.mem ∧ t.pc = p.entry + 72 ∧
      t.mem = zeroWords slot n s.mem ∧
      (∀ a w, t.mem.canWrite a w = s.mem.canWrite a w) := by
  induction n generalizing s with
  | zero => exact ⟨s, .nil _, clearFrame_self s, im, pc, rfl, fun _ _ => rfl⟩
  | succ n ih =>
    have ppc : s.pc = p.entry + 56 := by simpa using pc
    have remaining_sub : reg s 2 - 8 = BitVec.ofNat 64 (8*(n+1)) := by
      rw [remaining]
      have en : 8 * (n + 1 + 1) = 8 * (n+1) + 8 := by omega
      rw [en, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have addrEq : clearAddress s = slot + BitVec.ofNat 64 (8*(n+1)) := by
      rw [clearAddress, regSlot, remaining_sub]
    have fits := grants (n+1) (by omega) (by omega)
    have hwrite : s.mem.canWrite (clearAddress s) 8 = true := by rw [addrEq]; exact fits.1
    have apart : CodeApart p.entry (clearAddress s) 8 := by rw [addrEq]; exact fits.2
    have one := clearOne p.entry s im live ppc hwrite apart
    have lead : Steps p.entry (zeroTrace p slot (n+1)) s (clearState p.entry s) := by
      simpa [zeroTrace, event, addrEq] using one
    let u := clearState p.entry s
    have frame : ClearFrame s u := clear_act p s
    have imageU : HasImage p.entry u.mem := image_write64 im apart 0
    have newPc : u.pc = if n = 0 then p.entry + 72 else p.entry + 56 := by
      change clearNext p.entry s = _
      unfold clearNext
      rw [remaining_sub]
      have exit : (BitVec.ofNat 64 (8*(n+1)) = 8#64) ↔ n = 0 := by
        constructor
        · intro h
          have h' := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h'
          change 8*(n+1) = 8 at h'
          omega
        · rintro rfl
          rfl
      simp [show (8 : Word) = 8#64 from rfl, exit]
    have uSlot : reg u 4 = slot := (clearReg_preserved frame 4 (by decide)).trans regSlot
    have uWidth : reg u 2 = BitVec.ofNat 64 (8*(n+1)) := by
      have h : reg u 2 = reg s 2 - 8 := by
        simp [u, clearState, State.setPState, State.setMem, State.setPC, State.writeReg64,
          State.readReg64, RegFile.read, RegFile.write]
      exact h.trans remaining_sub
    have grantsU : ClearGrants p slot n u.mem := by
      intro j jMin jMax
      have h := grants j jMin (by omega)
      change (s.mem.write64 (clearAddress s) 0).canWrite _ _ = true ∧ _
      exact ⟨by simpa using h.1, h.2⟩
    obtain ⟨t, run, frameT, imageT, tpc, tmem, writable⟩ :=
      ih u (by omega) imageU (frame.1.trans live) newPc uSlot uWidth grantsU
    refine ⟨t, ?_, clearFrame_trans frame frameT, imageT, tpc, ?_, ?_⟩
    · rw [zeroTrace_recur]
      exact steps_append lead run
    · rw [tmem]
      simp [u, clearState, State.setPState, State.setPC, State.setMem, State.writeReg64, clearMemory,
        addrEq, zeroWords]
    · intro a w
      rw [writable]
      change (s.mem.write64 (clearAddress s) 0).canWrite a w = s.mem.canWrite a w
      simp

end Quic.AllocSlot.ARM64
