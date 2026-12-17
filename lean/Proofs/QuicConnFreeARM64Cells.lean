import Proofs.QuicConnFreeARM64Control
import Proofs.QuicConnFreeCell
import Proofs.QuicConnFreeARM64Fetch
import Proofs.QuicConnFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.ARM64

open Arm64
open Quic.Baseline Quic.ConnFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {d : Nat} {v w : Address} {mem : Bytes}

theorem stackMod (e : Loaded load a) : (buffers a).sp.toNat % 8 = 0 := by
  have h : (buffers a).sp.toNat % 16 = 0 := e.stackAligned
  omega

theorem frame_cell (e : Loaded load a) (bound : d + 8 ≤ 256) (align : d % 8 = 0) :
    Cell os.profile (buffers a) ((buffers a).stackBase os.profile + BitVec.ofNat 64 d) := by
  have sz := sizes os (buffers a)
  exact e.geometry.cell (stackMod e) (by rw [sz.stack]) (by rw [sz.stack]; exact bound) align

theorem free_cell (e : Loaded load a) (bound : d + 8 ≤ 256)
    (apart : d + 8 ≤ 128 ∨ 224 ≤ d)
    (s : Spill (saveBase (buffers a)) (saved a) mem) (value : Address) :
    Spill (saveBase (buffers a)) (saved a)
      (written mem ((buffers a).stackBase os.profile + BitVec.ofNat 64 d) value) := by
  have sz := sizes os (buffers a)
  have base : saveBase (buffers a) = (buffers a).stackBase os.profile + BitVec.ofNat 64 128 := by
    unfold saveBase frameBase Buffers.stackBase
    rw [sz.stack]
    bv_omega
  apply s.store
  intro i hi
  change i < 12 at hi
  rw [base,BitVec.add_assoc,← BitVec.ofNat_add,e.geometry.frameAddress (d := d) (by rw [sz.stack]; omega),
    e.geometry.frameAddress (d := 128+8 * i) (by rw [sz.stack]; omega)]
  omega

theorem releaseCell_eq (a : Invocation os) :
    releaseCell (buffers a) = (buffers a).stackBase os.profile + BitVec.ofNat 64 240 := by
  unfold releaseCell frameBase Buffers.stackBase
  rw [(sizes os (buffers a)).stack]
  bv_omega

theorem releaseCell_fit (e : Loaded load a) :
    Cell os.profile (buffers a) (releaseCell (buffers a)) := by
  rw [releaseCell_eq]
  exact frame_cell e (by decide) (by decide)

theorem releaseCell_store (e : Loaded load a) (s : Spill (saveBase (buffers a)) (saved a) mem)
    (value : Address) : Spill (saveBase (buffers a)) (saved a)
      (written mem (releaseCell (buffers a)) value) := by
  rw [releaseCell_eq]
  exact free_cell e (by decide) (by decide) s value

theorem inputCell_eq (a : Invocation os) :
    inputCell (buffers a) = (buffers a).stackBase os.profile + BitVec.ofNat 64 224 := by
  unfold inputCell frameBase Buffers.stackBase
  rw [(sizes os (buffers a)).stack]
  bv_omega

theorem inputCell_fit (e : Loaded load a) :
    Cell os.profile (buffers a) (inputCell (buffers a)) := by
  rw [inputCell_eq]
  exact frame_cell e (by decide) (by decide)

theorem inputCell_store (e : Loaded load a) (s : Spill (saveBase (buffers a)) (saved a) mem)
    (value : Address) : Spill (saveBase (buffers a)) (saved a)
      (written mem (inputCell (buffers a)) value) := by
  rw [inputCell_eq]
  exact free_cell e (by decide) (by decide) s value

theorem outputCell_eq (a : Invocation os) :
    outputCell (buffers a) = (buffers a).stackBase os.profile + BitVec.ofNat 64 232 := by
  unfold outputCell frameBase Buffers.stackBase
  rw [(sizes os (buffers a)).stack]
  bv_omega

theorem outputCell_fit (e : Loaded load a) :
    Cell os.profile (buffers a) (outputCell (buffers a)) := by
  rw [outputCell_eq]
  exact frame_cell e (by decide) (by decide)

theorem outputCell_store (e : Loaded load a) (s : Spill (saveBase (buffers a)) (saved a) mem)
    (value : Address) : Spill (saveBase (buffers a)) (saved a)
      (written mem (outputCell (buffers a)) value) := by
  rw [outputCell_eq]
  exact free_cell e (by decide) (by decide) s value

theorem Framed.word (e : Loaded load a) (f : Framed a s)
    (allowed : inside (buffers a).stateRegion v 8 ∨
      inside ((buffers a).stackWrite os.profile) v 8)
    (store : t.mem = s.mem.write64 v w) : Framed a t := by
  apply f.extend
  rw [store]
  exact MemoryFrame.word _ _ _ (fun _ hi => e.geometry.write_byte allowed hi)

theorem aligned_sp (e : Loaded load a) (stack : s.sp = frameBase (buffers a)) :
    s.spAligned = true := by
  apply Quic.StreamAdvance.ARM64.spAligned_of_mod
  have sz := sizes os (buffers a)
  have eq : frameBase (buffers a) = (buffers a).stackBase os.profile + BitVec.ofNat 64 128 := by
    unfold frameBase Buffers.stackBase
    rw [sz.stack]
    bv_omega
  rw [stack,eq,e.geometry.frameAddress (d := 128) (by rw [sz.stack]; omega),sz.stack]
  have bound := e.geometry.stackNonWrapping
  rw [sz.stack] at bound
  have align : (buffers a).sp.toNat % 16 = 0 := e.stackAligned
  omega

end Quic.ConnFree.ARM64
