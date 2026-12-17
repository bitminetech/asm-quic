import Proofs.QuicStreamNewRISCV64Control
import Proofs.QuicStreamNewProgress

noncomputable section
namespace Quic.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {d : Nat} {v w : Address} {mem : Bytes}

theorem stackMod (e : Loaded load a) : (buffers a).sp.toNat % 8 = 0 := by
  have h : (buffers a).sp.toNat % 16 = 0 := e.stackAligned
  omega

theorem frame_cell (e : Loaded load a) (bound : d + 8 ≤ 128) (align : d % 8 = 0) :
    Cell .linuxRV (buffers a) ((buffers a).stackBase .linuxRV + BitVec.ofNat 64 d) := by
  have sz := sizes (buffers a)
  exact e.geometry.cell (stackMod e) (by rw [sz.stack]) (by rw [sz.stack]; exact bound) align

theorem free_cell (e : Loaded load a) (bound : d + 8 ≤ 128)
    (apart : d + 8 ≤ 0 ∨ 104 ≤ d)
    (s : Spill (saveBase (buffers a)) (saved a) mem) (value : Address) :
    Spill (saveBase (buffers a)) (saved a)
      (written mem ((buffers a).stackBase .linuxRV + BitVec.ofNat 64 d) value) := by
  have sz := sizes (buffers a)
  have base : saveBase (buffers a) = (buffers a).stackBase .linuxRV + BitVec.ofNat 64 0 := by
    unfold saveBase frameBase Buffers.stackBase
    rw [sz.stack]
    bv_omega
  apply s.store
  intro i hi
  change i < 13 at hi
  rw [base,BitVec.add_assoc,← BitVec.ofNat_add,e.geometry.frameAddress (d := d) (by rw [sz.stack]; omega),
    e.geometry.frameAddress (d := 0+8 * i) (by rw [sz.stack]; omega)]
  omega

theorem inputCell_eq (a : Invocation) :
    inputCell (buffers a) = (buffers a).stackBase .linuxRV + BitVec.ofNat 64 112 := by
  unfold inputCell frameBase Buffers.stackBase
  rw [(sizes (buffers a)).stack]
  bv_omega

theorem inputCell_fit (e : Loaded load a) :
    Cell .linuxRV (buffers a) (inputCell (buffers a)) := by
  rw [inputCell_eq]
  exact frame_cell e (by decide) (by decide)

theorem inputCell_store (e : Loaded load a) (s : Spill (saveBase (buffers a)) (saved a) mem)
    (value : Address) : Spill (saveBase (buffers a)) (saved a)
      (written mem (inputCell (buffers a)) value) := by
  rw [inputCell_eq]
  exact free_cell e (by decide) (by decide) s value

theorem outputCell_eq (a : Invocation) :
    outputCell (buffers a) = (buffers a).stackBase .linuxRV + BitVec.ofNat 64 120 := by
  unfold outputCell frameBase Buffers.stackBase
  rw [(sizes (buffers a)).stack]
  bv_omega

theorem outputCell_fit (e : Loaded load a) :
    Cell .linuxRV (buffers a) (outputCell (buffers a)) := by
  rw [outputCell_eq]
  exact frame_cell e (by decide) (by decide)

theorem outputCell_store (e : Loaded load a) (s : Spill (saveBase (buffers a)) (saved a) mem)
    (value : Address) : Spill (saveBase (buffers a)) (saved a)
      (written mem (outputCell (buffers a)) value) := by
  rw [outputCell_eq]
  exact free_cell e (by decide) (by decide) s value

theorem Framed.word (f : Framed a s) (frame : CallFrame a t)
    (allowed : canWrite (buffers a) v 8)
    (store : bytes a t = written (bytes a s) v w) : Framed a t := by
  refine ⟨frame,?_⟩
  intro x away
  rw [store, ← f.2 _ away]
  unfold written Write.apply
  dsimp only
  rw [if_neg]
  intro hit
  exact allowed.2.2.elim (fun h => away.1 (submem h hit)) (fun h => away.2 (submem h hit))

end Quic.StreamNew.RISCV64
