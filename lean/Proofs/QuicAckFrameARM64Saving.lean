import Proofs.QuicAckFrameARM64Transfer
import Proofs.QuicAckFrameSaving

namespace Quic.AckFrame.ARM64

open Arm64
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def original (a : Invocation os) := bytes a.initial.mem

abbrev SavingAt (a : Invocation os) (lo hi : Nat) (s : State) :=
  Saving (buffers a) (original a) (saveBase (buffers a)) (saved a) lo hi (bytes s.mem)

theorem save_position (a : Invocation os) (j : Nat) :
    saveBase (buffers a) + BitVec.ofNat 64 (8*j) =
      (buffers a).fp os.profile + BitVec.ofNat 64 (48+8*j) := by
  rw [← frame_eq _ os,saveBase,frameBase,BitVec.ofNat_add]
  bv_omega

theorem save_cell (e : Loaded load a) (j : Nat) (hi : j < (saved a).length) :
    Cell os.profile (buffers a) (saveBase (buffers a) + BitVec.ofNat 64 (8*j)) := by
  change j < 8 at hi
  exact e.geometry.cell (save_position a j)
    (by rw [show Registered.frame os.profile = 144 by cases os <;> rfl] <;> omega) (by omega)

theorem save_address (e : Loaded load a) (j : Nat) (hi : j < (saved a).length) :
    (saveBase (buffers a) + BitVec.ofNat 64 (8*j)).toNat =
      (saveBase (buffers a)).toNat + 8*j := by
  have c := save_cell e j hi
  have := e.geometry.fp_nat
  have lo := e.geometry.below
  change j < 8 at hi
  rw [show saveBase (buffers a) = (buffers a).fp os.profile + 48 by
    rw [← frame_eq _ os,saveBase,frameBase];bv_omega]
  have frameSize : Registered.frame os.profile = 144 := by cases os <;> rfl
  unfold writable at lo
  simp only [buffers, BitVec.toNat_add, BitVec.toNat_ofNat, show (48 : Address).toNat = 48 by rfl]
  omega

end Quic.AckFrame.ARM64
