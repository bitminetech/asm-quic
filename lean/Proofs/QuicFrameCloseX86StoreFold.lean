import Proofs.QuicFrameCloseX86DrainRun
import Proofs.QuicFrameCloseStoreFrame
namespace Quic.FrameClose.X86_64

open X86
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

theorem storeSpill (e : Loaded load a) (h : DrainReady a s) {xs : Stores}
    (ok : allWords (destination os.profile a.b) xs) :
    Spill (saveBase (buffers a)) (saved a) (applyWords (bytes s.mem) xs) := by
  apply h.held.spill.keep
  intro j hj
  apply unchangedWord e.geometry ok (save_cell e j hj).read
  rw [save_address e j hj]
  have pos := e.geometry.fp_nat
  have lo := e.geometry.below
  have size : Registered.frame os.profile = 72 := by cases os <;> rfl
  unfold writable at lo
  unfold saveBase
  rw [frame_eq _ os]
  simp only [buffers,BitVec.toNat_add,show (40 : Address).toNat = 40 by rfl]
  omega

theorem storeFold (e : Loaded load a) {xs : Stores}
    (ok : allWords (destination os.profile a.b) xs) (m : Mem) :
    MemoryFrame (Writable os.profile a.b) m (Quic.ConnDrain.X86_64.applyStores m xs) ∧
    bytes (Quic.ConnDrain.X86_64.applyStores m xs) = applyWords (bytes m) xs := by
  induction xs generalizing m with
  | nil => exact ⟨MemoryFrame.refl _ _,rfl⟩
  | cons x xs ih =>
    have good := ok x List.mem_cons_self
    let n := m.writeSize .q x.1 x.2
    have frame : MemoryFrame (Writable os.profile a.b) m n :=
      MemoryFrame.word _ _ _ (fun _ hi => e.geometry.write_byte (good.region e.geometry) hi)
    obtain ⟨tail,same⟩ := ih (fun z hz => ok z (List.mem_cons_of_mem _ hz)) n
    refine ⟨MemoryFrame.trans frame tail,?_⟩
    change bytes (Quic.ConnDrain.X86_64.applyStores n xs) = applyWords (written (bytes m) x.1 x.2) xs
    rw [same,← store8_bytes m _ _ (good.fit e.geometry)]

end Quic.FrameClose.X86_64
