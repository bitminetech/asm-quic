import Proofs.QuicFrameCloseRISCV64DrainRun
import Proofs.QuicFrameCloseStoreFrame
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

theorem storeSpill (e : Loaded load a) (h : DrainReady a s) {xs : Stores}
    (ok : allWords (destination .linuxRV a.b) xs) :
    Spill (saveBase (buffers a)) (saved a) (applyWords (bytes a s) xs) := by
  apply h.held.spill.keep
  intro j hj
  apply unchangedWord e.geometry ok (save_cell e j hj).read
  rw [save_address e j hj]
  unfold saveBase
  rw [frame_eq _]
  exact Nat.le_add_right _ _

open Quic.RISCV64.WordRAM

def memoryStores (a : Invocation) (s : RAMMachine) (xs : Stores) :=
  xs.foldl (fun z x => patchWord z (a.physical x.1) x.2) s

theorem storeFold (e : Loaded load a) {xs : Stores}
    (ok : allWords (destination .linuxRV a.b) xs) (s : RAMMachine) :
    (∀ i, a.footprint i → s.mem[i]? = (memoryStores a s xs).mem[i]?) ∧
    bytes a (memoryStores a s xs) = applyWords (bytes a s) xs := by
  induction xs generalizing s with
  | nil => exact ⟨fun _ _ => rfl,rfl⟩
  | cons x xs ih =>
    have good := ok x List.mem_cons_self
    have scope : canWrite a.b x.1 8 := ⟨.inr (.inr rfl),
      good.elim (fun q => q.2) (fun q => q.2),good.region e.geometry⟩
    let n := patchWord s (a.physical x.1) x.2
    have mem : bytes a n = written (bytes a s) x.1 x.2 :=
      store_bytes (s := s) e (good.fit e.geometry) scope x.2
    obtain ⟨tail,same⟩ := ih (fun z hz => ok z (List.mem_cons_of_mem _ hz)) n
    refine ⟨?_,?_⟩
    · intro i hi
      apply Eq.trans _ (tail i hi)
      symm
      apply patch_outside s (a.physical x.1) 8 x.2 i
      intro j hj eq
      apply e.writesApart _ _ scope j hj
      rwa [e.writeLinear _ _ scope j hj,← eq]
    · change bytes a (memoryStores a n xs) = applyWords (written (bytes a s) x.1 x.2) xs
      rw [same,mem]

end Quic.FrameClose.RISCV64
