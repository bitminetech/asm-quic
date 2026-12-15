import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Pressure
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

open Quic.CloseTimer.RISCV64 (add_immediate)
open Sail.ConcurrencyInterfaceV1.PreSail

theorem saveAddr (c : Call) (j : Nat) :
    savedAt c.g.d j = Offset (frame c.g.d.b).base (8*j) := rfl

theorem stackRead (c : Call) {j : Nat} (hj : j < 13) :
    canRead c.g.d.b (savedAt c.g.d j) 8 := by
  have top : 8*j+8 ≤ stackLimit .linuxRV := by change _ ≤ 144;omega
  exact ⟨.inr rfl, slotAlign c.g.d (i := 8*j) (by omega) (by omega),
    .inr (.inr (slotWithin c.g.d top))⟩

theorem loadSaved {data : Bytes} (h : Ready c data s) {j : Nat} (hj : j < 13)
    (imm : BitVec 12) (r : regidx) (eq : sign_extend (m := 64) imm = BitVec.ofNat 64 (8*j))
    (wr : (wX_bits r (savedValue c.g.s j)).run s = .ok () t) :
    (execute_LOAD imm (.Regidx 2) r false 8).run s = .ok (.Retire_Success ()) t := by
  have sp : (rX_bits (.Regidx 2)).run s = .ok (frame c.g.d.b).base s := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x2 _ h.sp]
  have addr : (frame c.g.d.b).base + sign_extend (m := 64) imm = savedAt c.g.d j := by
    rw [eq];rfl
  refine loadWord c h.stable imm _ r _ sp ?_ ?_ ?_
  · rw [addr];exact stackRead c hj
  · rw [addr];exact (stackRead c hj).2.1
  · rw [addr,h.view.saved hj];exact wr

end Quic.HistoryReserve.RVBody
