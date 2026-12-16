import Proofs.RISCV64ResidentWord
import Proofs.QuicHistoryReserveImages
import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Invariant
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

open HeapAlloc.RISCV64 (patch patch_outside)

theorem patchControl (c : Call) (s : RAMMachine) (v x : Address)
    (wr : canWrite c.g.d.b v 8) :
    ResidentFrame (protectedBytes c.g) s (patch s (c.g.physical v) 8 x) := by
  refine ⟨?_,?_,RetainsRAM.patchWordRAM s (c.g.physical v) x⟩
  · intro r _
    have same : (patch s (c.g.physical v) 8 x).regs = s.regs := rfl
    rw [same]
  · intro i hi
    symm
    apply patch_outside
    intro j hj eq
    have bad := protectedStore c v 8 wr j hj
    rw [c.loaded.writeLinear v 8 wr j hj,← eq] at bad
    exact bad hi

theorem Frame.extend (f : Frame c s) (more : ResidentFrame (protectedBytes c.g) s t) :
    Frame c t := fun i hi => (more.2 i (Or.inr hi)).symm.trans (f _ hi)

variable {data : Bytes} {n : Nat}

theorem View.saved (h : View c data n s) {j : Nat} (small : j < n) :
    mappedBytes (mapping c.g s) (savedAt c.g.d j) 8 = savedValue c.g.s j := by
  apply BitVec.eq_of_toNat_eq
  rw [← readView c s _ 8 (savedFits c.g.d (Nat.lt_of_lt_of_le small h.bound)),h.stack _ small]

theorem View.loadSlots (h : View c data n s) :
    mappedBytes (mapping c.g s) (Offset c.g.d.b.request 8) 8 = BitVec.ofNat 64 c.g.d.a.requestSlots := by
  have valid : c.g.d.b.request.toNat + 16 ≤ 2^64 := c.g.d.valid.request
  have e : (Offset c.g.d.b.request 8).toNat = c.g.d.b.request.toNat + 8 :=
    HeapAlloc.Registered.offset_nat c.g.d.valid.request (d := 8) (w := 8) (Nat.le_refl _) (by decide)
  rw [← entrySlots c.loaded.entry h.frame,readView c s _ _ (by rw [e];omega)]
  simp

theorem View.loadConn (h : View c data n s) :
    mappedBytes (mapping c.g s) c.g.d.b.request 8 = BitVec.ofNat 64 c.g.d.a.connection.start := by
  have valid : c.g.d.b.request.toNat + 16 ≤ 2^64 := c.g.d.valid.request
  rw [← entryConn c.loaded.entry h.frame,readView c s _ _ (by omega)]
  simp

end Quic.HistoryReserve.RVBody
