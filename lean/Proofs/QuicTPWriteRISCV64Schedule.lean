import Expected.QuicTPWriteRISCV64Children
import Proofs.QuicTPIntRISCV64Baseline

noncomputable section
namespace Quic.TPWrite.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM Quic.TPInt.RISCV64
open Quic.TPWrite.Registered

set_option maxHeartbeats 2000000

variable {a : Invocation} {s t u : RAMMachine} {p q : CallPlan}

theorem Schedule.step (h : Schedule a s p) (k : Schedule a s q) (base : Address) :
    advance base p = advance base q := by
  have w : Vlen.RISCV64.fuel p.width = Vlen.RISCV64.fuel q.width := by
    simp only [Vlen.RISCV64.fuel,h.value,k.value]
  have v (i : Fin 3) : Vput.RISCV64.fuel (p.stage i).leaf =
      Vput.RISCV64.fuel (q.stage i).leaf := by
    simp only [Vput.RISCV64.fuel,h.data,k.data,h.capacity,k.capacity]
  funext r
  simp only [advance,w,v,h.target,k.target]

theorem runs.unique (x : runs a s t) (y : runs a s u) : t = u := by
  obtain ⟨p,h,one⟩ := x
  obtain ⟨q,k,two⟩ := y
  unfold Returned at one two
  rw [h.step k,h.target] at one
  rw [k.target] at two
  exact Quic.SetLossTimer.RFC9002.First.unique one two

end Quic.TPWrite.RISCV64
