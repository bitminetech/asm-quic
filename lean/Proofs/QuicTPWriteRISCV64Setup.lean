import Proofs.QuicTPWriteRISCV64Read

noncomputable section
namespace Quic.TPWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Baseline (Region)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.TPInt.RISCV64.RegisteredTarget (body width writer)
open EthLib.Networking.Quic (Varint)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : Varint}

open Quic.TPInt.RISCV64
open Quic.CloseTimer.RISCV64 (wordRegs)

def preparing (a : Invocation) (s : RAMMachine) (key v : Varint) (n : Nat) :=
  setupState (savedState a s 13) (a.b.child .integer) (setupData a.b key v) n

theorem Prepared.preparingFrame (h : Prepared a k key v s) (e : Loaded l a) (n : Nat) :
    PlatformFrame a (preparing a s key v n) := by
  have f0 : PlatformFrame a (preparing a s key v 0) := h.savedFrame e 13 (by decide)
  have f1 : PlatformFrame a (preparing a s key v 1) :=
    ((f0.next _).change .x18 _ (by simp [platformReg,volatileReg,ScratchRegister])).pc _
  have f2 : PlatformFrame a (preparing a s key v 2) :=
    ((f1.next _).change .x9 _ (by simp [platformReg,volatileReg,ScratchRegister])).pc _
  have f3 : PlatformFrame a (preparing a s key v 3) :=
    ((f2.next _).change .x19 _ (by simp [platformReg,volatileReg,ScratchRegister])).pc _
  have f4 : PlatformFrame a (preparing a s key v 4) :=
    ((f3.next _).change .x20 _ (by simp [platformReg,volatileReg,ScratchRegister])).pc _
  have f5 : PlatformFrame a (preparing a s key v 5) :=
    ((f4.next _).change .x10 _ (by simp [platformReg,volatileReg,ScratchRegister])).pc _
  have f6 : PlatformFrame a (preparing a s key v 6) :=
    ((f5.next _).change .x11 _ (by simp [platformReg,volatileReg,ScratchRegister])).pc _
  match n with
  | 0 => exact f0
  | 1 => exact f1
  | 2 => exact f2
  | 3 => exact f3
  | 4 => exact f4
  | 5 => exact f5
  | n+6 => exact f6

theorem Prepared.setup (h : Prepared a k key v s) (e : Loaded l a) (z : Environment a) :
    SetupEntry (savedState a s 13) (a.b.child .integer) (setupData a.b key v) := by
  obtain ⟨_,pc,sp,_⟩ := save_chain_equal _ _ _ _ _ (h.prologue e z)
  refine ⟨pc,sp.trans (congrArg some e.childBase),?_,?_,?_,?_,?_,?_⟩
  · exact (savedOther a s 13 .x13 (by decide) (by decide) (by decide)).trans h.out
  · exact (savedOther a s 13 .x11 (by decide) (by decide) (by decide)).trans h.value
  · let q := setupBefore (preparing a s key v 0) (a.b.child .integer) 0
    have ptr : q.regs.get? .x10 = some (field .linuxRV a.b 0) := by
      simp (disch := decide) only [q,preparing,setupBefore,setupState,setupFinish,read_put_other]
      exact (savedOther a s 13 .x10 (by decide) (by decide) (by decide)).trans h.arg
    have value : arguments a q (field .linuxRV a.b 0) = _ :=
      (arguments_mem (s := savedState a s 13) rfl).trans
        ((h.afterSaveRead e z (d := 0) (by decide) (by decide)).trans h.idWord)
    exact (e.localField (j := 0) (by decide) (by decide)).load e
      ((h.preparingFrame e 0).next _) (xregRead q 10 (by simp [ValidReg]) _ ptr)
      (off := 0) (BitVec.add_zero _) value
  · let q := setupBefore (preparing a s key v 1) (a.b.child .integer) 1
    have ptr : q.regs.get? .x11 = some (field .linuxRV a.b 8) := by
      simp (disch := decide) only [q,preparing,setupBefore,setupState,setupFinish,read_put_other]
      exact (savedOther a s 13 .x11 (by decide) (by decide) (by decide)).trans h.value
    have value : arguments a q (field .linuxRV a.b 8) = _ :=
      (arguments_mem (s := savedState a s 13) rfl).trans
        ((h.afterSaveRead e z (d := 8) (by decide) (by decide)).trans h.valueWord)
    exact (e.localField (j := 8) (by decide) (by decide)).load e
      ((h.preparingFrame e 1).next _) (xregRead q 11 (by simp [ValidReg]) _ ptr)
      (off := 0) (BitVec.add_zero _) value
  · let q := setupBefore (preparing a s key v 2) (a.b.child .integer) 2
    have ptr : q.regs.get? .x12 = some (field .linuxRV a.b 16) := by
      simp (disch := decide) only [q,preparing,setupBefore,setupState,setupFinish,read_put_other]
      exact (savedOther a s 13 .x12 (by decide) (by decide) (by decide)).trans h.cap
    have value : arguments a q (field .linuxRV a.b 16) = _ :=
      (arguments_mem (s := savedState a s 13) rfl).trans
        ((h.afterSaveRead e z (d := 16) (by decide) (by decide)).trans h.available)
    exact (e.localField (j := 16) (by decide) (by decide)).load e
      ((h.preparingFrame e 2).next _) (xregRead q 12 (by simp [ValidReg]) _ ptr)
      (off := 0) (BitVec.add_zero _) value
  · intro i
    have f := h.preparingFrame e i.val
    obtain ⟨_,_,_,_,zca,land⟩ := e.live _ f
    have ok : ∀ i : Fin 6,
        let off := ([28,32,34,38,40,42] : List Nat)[i.val]
        off < 368 ∧ off % 2 = 0 := by decide +kernel
    have site : ∀ i : Fin 6, ([28,32,34,38,40,42,44] : List Nat)[i.val]! =
        ([28,32,34,38,40,42] : List Nat)[i.val] := by decide +kernel
    dsimp only [setupPC,linkedAddress]
    rw [site i]
    exact ⟨z.even (ok i).2,zca,land,z.fetch f (ok i).1 (ok i).2⟩

end Quic.TPWrite.RISCV64
