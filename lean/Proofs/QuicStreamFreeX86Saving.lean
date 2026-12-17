import Proofs.QuicStreamFreeX86Return
import Proofs.QuicStreamFreeProgress
import Proofs.QuicStreamFreeX86Fetch
import Proofs.QuicStreamFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.X86_64

open X86
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def original (a : Invocation os) := stateBytes (bytes a.initial.mem) (buffers a)

abbrev SavingAt (a : Invocation os) (lo hi : Nat) (s : Cpu) :=
  Saving (buffers a) (original a) (saveBase (buffers a)) (saved a) lo hi (bytes s.mem)

theorem save_address (e : Loaded load a) (j : Nat) (hi : j < (saved a).length) :
    (saveBase (buffers a) + BitVec.ofNat 64 (8*j)).toNat =
      (saveBase (buffers a)).toNat + 8*j := by
  have lo := e.geometry.stackNonWrapping
  rw [(sizes os (buffers a)).stack] at lo
  change j < 6 at hi
  unfold saveBase frameBase
  simp [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega

theorem save_cell (e : Loaded load a) (j : Nat) (hi : j < (saved a).length) :
    Cell os.profile (buffers a) (saveBase (buffers a) + BitVec.ofNat 64 (8*j)) := by
  change j < 6 at hi
  have eq : saveBase (buffers a) + BitVec.ofNat 64 (8*j) =
      (buffers a).stackBase os.profile + BitVec.ofNat 64 (80+8*j) := by
    unfold saveBase frameBase Buffers.stackBase
    rw [(sizes os (buffers a)).stack,BitVec.ofNat_add]
    bv_omega
  rw [eq]
  exact frame_cell e (by omega) (by omega)

theorem offset_input (e : Loaded load a) (f : Framed a s) :
    s.mem.readSize .q (buffers a).offset = BitVec.ofNat 64 a.input.layout.stream := by
  have fit : (buffers a).offset.toNat + 8 ≤ 2^64 := e.geometry.offsetValid
  rw [read_word _ _ fit]
  exact e.geometry.offset_input a.input f.outside

end Quic.StreamFree.X86_64
