import Proofs.QuicFrameCloseRISCV64DrainGrant

noncomputable section
namespace Quic.FrameClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

open Quic.PTOPeriodUncapped.RISCV64 (relativeAddress)
open Quic.CloseTimer.RISCV64 (owns)

theorem drainStack (h : DrainReady a s) : s.regs.get? .x2 = some (a.b.childSP .linuxRV) := by
  change s.regs.get? .x2 = some (frameBase a.b - 0)
  rw [show frameBase a.b - 0 = frameBase a.b by bv_omega]
  exact h.held.sp

theorem fieldGrant (e : Loaded load a) (d : Nat) (hd : d + 8 ≤ 2520) (align : d % 8 = 0) :
    canWrite a.b (a.b.state + BitVec.ofNat 64 d) 8 := by
  refine ⟨.inr (.inr rfl),?_,.inl (e.geometry.stateField hd)⟩
  have off := offset_nat e.geometry.state (d := d) (w := 8) hd (by decide)
  simp only [Buffers.arena] at off
  rw [off]
  have := e.geometry.stateAlign
  omega

theorem timerSlotGrant (e : Loaded load a) {i : Nat} (hi : i < 6) :
    canWrite a.b (relativeAddress (a.b.childSP .linuxRV - 48) (8 * i)) 8 := by
  rw [childBase]
  have fit := subvalid e.geometry.scratch e.geometry.childScratch
  have small : 8 * i + 8 ≤ 48 := by omega
  have cell := inside_offset fit (d := 8 * i) (w := 8) small (by decide)
  refine ⟨.inr (.inr rfl),?_,.inr (subinside e.geometry.childScratch cell)⟩
  have off := offset_nat fit (d := 8 * i) (w := 8) small (by decide)
  change (relativeAddress (a.b.stackBase .linuxRV) (8 * i)).toNat = (a.b.stackBase .linuxRV).toNat + 8 * i at off
  rw [off,e.geometry.stack_nat]
  have := e.geometry.stackAlign
  have := e.geometry.below
  simp only [writable,Registered.frame,Quic.Put24.Contract.Profile.stack] at *
  omega

theorem physicalAway (e : Loaded load a) (s : RAMMachine) {v w : Address}
    (write : canWrite a.b w 8) (apart' : apart v 8 w 8) (i : Nat) (hi : i < 8) :
    ¬ owns (drainState a s).placement w 8 (a.physical (relativeAddress v i)).toNat := by
  rintro ⟨j,hj,eq⟩
  exact apart' i hi j hj (e.writeInjective w _ _ write j hj (BitVec.eq_of_toNat_eq eq)).symm

theorem physicalApart (e : Loaded load a) {v w : Address}
    (one : canWrite a.b v 8) (two : canWrite a.b w 8) (sep : apart v 8 w 8) :
    apart (a.physical v) 8 (a.physical w) 8 := by
  intro i hi j hj eq
  rw [← e.writeLinear _ _ one i hi,← e.writeLinear _ _ two j hj] at eq
  exact sep i hi j hj (e.writeInjective _ _ _ one i hi eq)

end Quic.FrameClose.RISCV64
