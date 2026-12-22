import Proofs.RISCV64ResidentWord
import Proofs.QuicActionRISCV64Loop

noncomputable section
namespace Quic.Action.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract Registered
open Quic.Baseline (Region)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {l : Load .linuxRV} {x : Guest} {s : RAMMachine}

def count (k : Registered.Public) := BitVec.ofNat 64 k.count
def amount (k : Registered.Public) := BitVec.ofNat 64 k.requested
def offset (k : Registered.Public) := BitVec.ofNat 64 k.actionOffset
def total (k : Registered.Public) := BitVec.ofNat 64 (k.count + k.requested)
def payload (k : Registered.Public) := address k.actions (k.actionOffset + 16)
def kind (x : Guest) := word x (reg x.machine .x11)

structure Begun (l : Load .linuxRV) (x : Guest) (s : RAMMachine) : Prop where
  frame : Fr x s
  context : CallFrame x.machine s
  same : s.mem = x.machine.mem
  pc : s.regs.get? .PC = some (address l.actualEntry (if (key l x).fits then 22 else 62))
  cnt : s.regs.get? .x5 = some (count (key l x))
  off : s.regs.get? .x7 = some (offset (key l x))
  listReg : s.regs.get? .x10 = some (key l x).actions
  request : s.regs.get? .x11 = some (key l x).request
  output : s.regs.get? .x12 = some (key l x).output
  size : s.regs.get? .x13 = some (amount (key l x))

theorem entryReg (h : Entry l x) (r : Register) [Inhabited (RegisterType r)]
    (mem : r ∈ [.x2, .x10, .x11, .x12]) :
    x.machine.regs.get? r = some (reg x.machine r) := by
  have hh := h.registers r mem
  unfold reg
  cases e : x.machine.regs.get? r <;> simp [e] at hh ⊢

theorem start (h : Entry l x) :
    ∃ s, Walk (continuation l) (beginTrace (key l x)) x.machine s ∧ Begun l x s := by
  let k := key l x
  let base := l.actualEntry
  let extent := word x k.actions
  have r10 : x.machine.regs.get? .x10 = some k.actions := entryReg h _ (by decide)
  have r11 : x.machine.regs.get? .x11 = some k.request := entryReg h _ (by decide)
  have r12 : x.machine.regs.get? .x12 = some k.output := entryReg h _ (by decide)
  have pc : x.machine.regs.get? .PC = some (address base 0) := by rw [address0]; exact h.pc
  have f : Fr x x.machine := resident_refl _ _
  have cnt : word x (address k.actions 16) = count k := by
    change _ = BitVec.ofNat 64 (word x (address k.actions 16)).toNat
    simp
  have sz : word x (address k.request 8) = amount k := by
    change _ = BitVec.ofNat 64 (word x (address k.request 8)).toNat
    simp
  have off : count k + 24 = offset k := by
    simp [count, offset, Registered.Public.actionOffset, listHeader, Nat.add_comm 24, BitVec.ofNat_add]
  let a := advance x.machine (address base 4) .x5 (count k)
  let b := advance a (address base 8) .x6 extent
  let c := advance b (address base 12) .x7 (offset k)
  let d := advance c (address base 16) .x6 (extent - offset k)
  let e := advance d (address base 18) .x13 (amount k)
  let t := moved e (address base (if k.fits then 22 else 62))
  have fa : Fr x a := Fr.advance f _ _ _ (by simp [ScratchRegister])
  have fb : Fr x b := Fr.advance fa _ _ _ (by simp [ScratchRegister])
  have fc : Fr x c := Fr.advance fb _ _ _ (by simp [ScratchRegister])
  have fd : Fr x d := Fr.advance fc _ _ _ (by simp [ScratchRegister])
  have fe : Fr x e := Fr.advance fd _ _ _ (by simp [ScratchRegister])
  have s0 := step0 h f pc r10 rfl (by simp [expectedReads, k]) (aligned h.geometry.listAligned 16 (by decide))
  rw [cnt] at s0
  have a10 : a.regs.get? .x10 = some k.actions := by
    simp [a,advance,put,Std.ExtDHashMap.get?_insert,r10]
  have s4 := step4 h fa (read_put _ _ _) a10 rfl (by simp [expectedReads,k,address0])
    (by rw [address0]; exact h.geometry.listAligned)
  rw [address0] at s4
  have b5 : b.regs.get? .x5 = some (count k) := by
    simp [b,a,advance,put,Std.ExtDHashMap.get?_insert]
  have s8 := step8 h fb (read_put _ _ _) b5
  rw [off] at s8
  have c6 : c.regs.get? .x6 = some extent := by simp [c,b,advance,put,Std.ExtDHashMap.get?_insert]
  have c7 : c.regs.get? .x7 = some (offset k) := by simp [c,advance,put,Std.ExtDHashMap.get?_insert]
  have s12 := step12 h fc (read_put _ _ _) c6 c7
  have d11 : d.regs.get? .x11 = some k.request := by
    simp [d,c,b,a,advance,put,Std.ExtDHashMap.get?_insert,r11]
  have s16 := step16 h fd (read_put _ _ _) d11 rfl (by simp [expectedReads,k])
    (aligned h.geometry.inputAligned 8 (by decide))
  rw [sz] at s16
  have e6 : e.regs.get? .x6 = some (extent - offset k) := by
    simp [e,d,advance,put,Std.ExtDHashMap.get?_insert]
  have e13 : e.regs.get? .x13 = some (amount k) := by simp [e,advance,put,Std.ExtDHashMap.get?_insert]
  have s18 := step18 h fe (read_put _ _ _) e6 e13
  have cond : (if branchCond (extent - offset k) (amount k) .BLTU then 62 else 22 : Nat) =
      (if k.fits then 22 else 62) := by
    have bounds : listHeader + k.count ≤ k.extent := h.geometry.admitted.1
    have size : extent.toNat = k.extent := h.listSize
    have cn : (count k).toNat = k.count := by rw [← cnt]; rfl
    have sn : (amount k).toNat = k.requested := by rw [← sz]; rfl
    have eq : (extent - offset k).toNat < (amount k).toNat ↔ ¬ k.fits := by
      have same := remainingWord (extent := extent) (count := count k) (requestSize := amount k)
        (by rw [cn, size]; exact bounds)
      dsimp only at same
      rw [off, size, cn, sn] at same
      rw [sn]
      exact same.trans Nat.not_le.symm
    simp only [branchCond, decide_eq_true_eq, eq]
    by_cases fit : k.fits <;> simp [fit]
  rw [cond] at s18
  have run := ((((s0.append s4).append s8).append s12).append s16).append s18
  refine ⟨t,run,Fr.moved fe _,⟨rfl,by
      apply Defined.moved
      apply Defined.advance
      apply Defined.advance
      apply Defined.advance
      apply Defined.advance
      apply Defined.advance
      exact Defined.refl _⟩,rfl,read_put _ _ _,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [t,e,d,c,b,a,moved,advance,put,Std.ExtDHashMap.get?_insert,r10,r11,r12] <;> rfl

theorem failure (h : Entry l x) (no : ¬ (key l x).fits) :
    ∃ t, Walk (continuation l) (traceAt (key l x)) x.machine t ∧
      Fr x t ∧ CallFrame x.machine t ∧ t.regs.get? .PC = some (continuation l) ∧
      t.regs.get? .x10 = some 1 ∧ t.mem = x.machine.mem := by
  obtain ⟨s, run, a⟩ := start h
  have pc := a.pc
  rw [if_neg no] at pc
  let b := advance s (address l.actualEntry 64) .x10 1
  have fb : Fr x b := Fr.advance a.frame _ _ _ (by simp [ScratchRegister])
  have tail := (step62 h a.frame pc).append (step64 h fb (read_put _ _ _))
  refine ⟨moved b (continuation l),?_,Fr.moved fb _,CallFrame.trans a.context ⟨rfl,by
      apply Defined.moved
      apply Defined.advance
      exact Defined.refl _⟩,
    read_put _ _ _,?_,a.same⟩
  · rw [traceAt, if_neg no]; exact run.append tail
  · simp [moved,b,advance,put,Std.ExtDHashMap.get?_insert]

end Quic.Action.RISCV64
