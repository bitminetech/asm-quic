import Proofs.QuicFrameCloseRISCV64DrainAccess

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
open Quic.CloseTimer.RISCV64 (slot frameBase keptInputs)
open Quic.CloseTimer.RISCV64 renaming writeLocations → timerWords
open Quic.ConnDrain.RISCV64 (writeLocations readLocations)

theorem alignedWords {v w : Address} (x : v.toNat % 8 = 0) (y : w.toNat % 8 = 0)
    (ne : v ≠ w) : apart v 8 w 8 := by
  have diff : v.toNat ≠ w.toNat := fun h => ne (BitVec.eq_of_toNat_eq h)
  intro i hi j hj eq
  have he := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at he
  omega

theorem timerWrite (e : Loaded load a) (s : RAMMachine) {v : Address}
    (h : v ∈ timerWords (drainState a s).call.timer) : canWrite a.b v 8 := by
  simp only [timerWords,List.mem_append,List.mem_map,List.mem_range,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with ⟨i,hi,rfl⟩|rfl|rfl|rfl|rfl
  · exact timerSlotGrant e (i := i) (by omega)
  · exact fieldGrant e 2296 (by decide) (by decide)
  · exact fieldGrant e 2336 (by decide) (by decide)
  · exact fieldGrant e 2304 (by decide) (by decide)
  · exact fieldGrant e 2344 (by decide) (by decide)

theorem drainWrite (e : Loaded load a) (s : RAMMachine) {v : Address}
    (h : v ∈ writeLocations (drainState a s).call) : canWrite a.b v 8 := by
  simp only [writeLocations,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact fieldGrant e 8 (by decide) (by decide)
  · exact fieldGrant e 72 (by decide) (by decide)
  · exact fieldGrant e 80 (by decide) (by decide)

theorem drainRead (e : Loaded load a) (s : RAMMachine) {v : Address}
    (h : v ∈ readLocations (drainState a s).call) : v.toNat % 8 = 0 := by
  simp only [readLocations,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact (fieldGrant e 8 (by decide) (by decide)).2.1
  · exact (fieldGrant e 72 (by decide) (by decide)).2.1
  · exact (peerCell e.geometry).aligned

theorem keptGrant (e : Loaded load a) (s : RAMMachine) {v : Address}
    (h : v ∈ keptInputs (drainState a s).call.timer) : v = a.b.now ∨ canWrite a.b v 8 := by
  simp only [keptInputs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr (fieldGrant e 2272 (by decide) (by decide))
  · exact .inr (fieldGrant e 2280 (by decide) (by decide))
  · exact .inr (fieldGrant e 2096 (by decide) (by decide))

theorem clockApart (e : Loaded load a) {v : Address} (h : canWrite a.b v 8) :
    apart a.b.now 8 v 8 := by
  have g := e.geometry
  rcases h.2.2 with x|x
  · exact separateBytes g.clockValid g.state (g.inputs _ (by simp) _ (by simp)) (coversBase _ _) x
  · exact separateBytes g.clockValid g.stack (g.inputs _ (by simp) _ (by simp)) (coversBase _ _) (Geometry.inStack x)

theorem clockMapped (e : Loaded load a) (d : DrainLease a) {v : Address} (h : canWrite a.b v 8) :
    apart (a.physical v) 8 (a.physical a.b.now) 8 := by
  intro i hi j hj eq
  rw [← e.writeLinear _ _ h i hi,← d.clockLinear j hj] at eq
  exact clockApart e h j hj i hi (e.writeInjective _ _ _ h i hi eq).symm

end Quic.FrameClose.RISCV64
