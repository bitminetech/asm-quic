import Expected.QuicSetLossTimerRFCRISCV64Fetched
import Proofs.RISCV64LinuxRAM

noncomputable section
namespace Quic.SetLossTimer.RFC9002.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

theorem Fetched.kept (h : Fetched base s es t) : Unchanged s t := by
  induction h with
  | done => exact .refl _
  | next _ _ other _ ih => exact other.trans ih

theorem Unchanged.putReg {s t : RAMMachine} {r : Register} {v : RegisterType r}
    (vol : r ∈ temporary) (h : Unchanged s t) : Unchanged s (put t r v) := by
  intro q hq
  exact (read_put_other t r q v (fun e => hq (e.symm ▸ vol))).trans (h q hq)

theorem Unchanged.store {s t : RAMMachine} {p w : Word} (h : Unchanged s t) :
    Unchanged s (patchWord t p w) := by
  intro q hq
  have regs : (patchWord t p w).regs = t.regs := by
    simp [patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide]
  rw [regs]
  exact h q hq

macro "keepRegisters" : tactic =>
  `(tactic| repeat' first
    | exact Unchanged.refl _
    | apply Unchanged.putReg (by decide)
    | apply Unchanged.store
    | split)

end Quic.SetLossTimer.RFC9002.RISCV64
