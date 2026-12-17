import Proofs.QuicOnOpenStreamRISCV64Gate
import Proofs.QuicOnOpenStreamRequest

noncomputable section
namespace Quic.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.HeapAlloc (noBlock)

variable {m : Bytes} {d : Nat} {v w : Address}

def localAt (b : Buffers) (d : Nat) := frameBase b + BitVec.ofNat 64 d

theorem temp_position (e : Loaded load a) (hi : d+8 ≤ 160) (aligned : d%8 = 0) :
    Cell .linuxRV a.b (localAt a.b d) ∧
    (localAt a.b d).toNat = (a.b.fp .linuxRV).toNat + d := by
  have size : Registered.frame .linuxRV = 160 := by rfl
  have eq : localAt a.b d = a.b.fp .linuxRV + BitVec.ofNat 64 d := by
    rw [localAt,frame_eq a.b]
  exact ⟨e.geometry.cell eq (by omega) aligned,
    (e.geometry.slot (n := 8) eq (by omega) (by decide) aligned).2.1⟩

theorem temp_store (e : Loaded load a) (c : Control a m s) (lo : 80 ≤ d)
    (hi : d + 8 ≤ 160) (aligned : d%8 = 0)
    (eq : bytes a t = written (bytes a s) (localAt a.b d) w) :
    View a.b (bytes a t) m ∧ Spill (saveBase a.b) (saved a) (bytes a t) := by
  obtain ⟨cell,pos⟩ := temp_position e (d := d) (by omega) aligned
  rw [eq]
  refine ⟨c.view.stack e.geometry cell.read _,?_⟩
  · intro j hj
    have savedPos := saved_position e j hj
    change j < 10 at hj
    rw [wordPreserved _ _ _ _ (by omega)]
    exact c.spill j hj

theorem request_staged (e : Loaded load a) (first : wordAt (bytes a s) (a.b.request .linuxRV) = a.x.offset)
    (eq : bytes a t = written (written (bytes a s) (localAt a.b 88) (BitVec.ofNat 64 noBlock))
      (localAt a.b 96) (BitVec.ofNat 64 a.x.tag)) :
    Staged .linuxRV a.b a.x (bytes a t) := by
  have one := e.geometry.request.2.1
  have sz : requestAt .linuxRV = 80 := by rfl
  have two := (temp_position e (d := 88) (by decide) (by decide)).2
  have three := (temp_position e (d := 96) (by decide) (by decide)).2
  refine staged_write (u := localAt a.b 88) (w := localAt a.b 96) first ?_ ?_ eq <;> omega

end Quic.OnOpenStream.RISCV64
