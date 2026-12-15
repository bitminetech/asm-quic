import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Word
noncomputable section
namespace Quic.HistoryReserve.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)

open Sail.ConcurrencyInterfaceV1.PreSail
open HeapAlloc.RISCV64 (patch)
set_option linter.unusedSimpArgs false

def At (c : Call) (data : Bytes) (i : Nat) (s : RAMMachine) :=
  Ready c data s ∧ s.regs.get? .PC = some (Offset c.g.d.b.entry i)

variable {data : Bytes} {i j : Nat}

theorem Ready.set (h : Ready c data s) (r : Register) (x : RegisterType r)
    (ok : scratch r ∨ r ∈ saved) (sp : Register.x2 ≠ r) :
    Ready c data (setReg s r x) :=
  ⟨h.view,h.stable.set r x ok,h.frame,(read_put_other _ _ _ _ sp).trans h.sp⟩

theorem Ready.phaseAt (h : Ready c data s) (j : Nat) : Ready c data (phase c s j) :=
  h.set .nextPC _ (by simp [scratch]) (by decide)

theorem Ready.atPC (h : Ready c data s) (j : Nat) :
    At c data j (setReg s .PC (Offset c.g.d.b.entry j)) :=
  ⟨h.set .PC _ (by simp [scratch]) (by decide),read_put _ _ _⟩

theorem loadRam (h : Ready c data s) (imm : BitVec 12) (src dst : regidx) (p : Address)
    (source : (rX_bits src).run s = .ok p s)
    (eq : p + sign_extend (m := 64) imm = Offset c.g.d.b.state i)
    (fit : Span c.g.d i 8)
    (dest : (wX_bits dst (word data i)).run s = .ok () t) :
    (execute_LOAD imm src dst false 8).run s = .ok (.Retire_Success ()) t := by
  refine loadWord c h.stable imm src dst p source ?_ ?_ ?_
  · rw [eq];exact ⟨.inr rfl,fit.even (by decide),.inl (fit.access (by decide))⟩
  · rw [eq];exact fit.even (by decide)
  · have val : mappedBytes (mapping c.g s) (Offset c.g.d.b.state i) 8 = word data i := by
      apply BitVec.eq_of_toNat_eq
      rw [stateLoad h.view.state fit.fit (by decide),wordNat]
    rw [eq,val];exact dest

theorem storeRam (h : Ready c data s) (imm : BitVec 12) (base src : regidx) (p x : Address)
    (ptr : (rX_bits base).run s = .ok p s) (value : (rX_bits src).run s = .ok x s)
    (eq : p + sign_extend (m := 64) imm = Offset c.g.d.b.state i)
    (fit : Span c.g.d i 8) :
    (execute_STORE imm src base 8).run s = .ok (.Retire_Success ()) (ramPut c s i x) := by
  have wr := storeWord c h.stable imm base src p x ptr value
    (by rw [eq];exact ⟨.inr rfl,fit.even (by decide),.inl (fit.access (by decide))⟩)
    (by rw [eq];exact fit.even (by decide))
  rw [eq,show x.setWidth (8*8) = x from BitVec.setWidth_eq _] at wr
  exact wr

end Quic.HistoryReserve.RVBody
