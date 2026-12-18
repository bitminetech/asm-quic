import Proofs.QuicOnStreamWriteRISCV64Decision

noncomputable section
namespace Quic.OnStreamWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {m : Bytes} {d : Nat} {v w : Address}

def localAt (b : Buffers) (d : Nat) := frameBase b + BitVec.ofNat 64 d

theorem temp_position (e : Loaded load a) (hi : d+8 ≤ 112) (aligned : d%8 = 0) :
    Cell .linuxRV a.b (localAt a.b d) ∧
    (localAt a.b d).toNat = (a.b.fp .linuxRV).toNat + d := by
  have size : Registered.frame .linuxRV = 112 := by rfl
  have eq : localAt a.b d = a.b.fp .linuxRV + BitVec.ofNat 64 d := by
    rw [localAt,frame_eq a.b]
  exact ⟨e.geometry.cell eq (by omega) aligned,
    (e.geometry.slot (n := 8) eq (by omega) (by decide) aligned).2.1⟩

theorem temp_store (e : Loaded load a) (c : Control a m s) (lo : 80 ≤ d)
    (hi : d + 8 ≤ 112) (aligned : d%8 = 0)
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

theorem request_addr (b : Buffers) :
    b.request .linuxRV = frameBase b + 96 := by
  rw [Geometry.request_eq,← frame_eq b]
  rfl

theorem output_addr (b : Buffers) :
    b.output .linuxRV = frameBase b + 104 := by
  rw [Geometry.output_eq,← frame_eq b]
  rfl

theorem request_cell (e : Loaded load a) :
    Cell .linuxRV a.b (a.b.request .linuxRV) :=
  ⟨Geometry.inStack e.geometry.request.1,e.geometry.request.1,
    subvalid e.geometry.scratch e.geometry.request.1,e.geometry.request.2.2⟩

theorem output_cell (e : Loaded load a) :
    Cell .linuxRV a.b (a.b.output .linuxRV) :=
  ⟨Geometry.inStack e.geometry.output.1,e.geometry.output.1,
    subvalid e.geometry.scratch e.geometry.output.1,e.geometry.output.2.2⟩

theorem request_store (e : Loaded load a) (c : Control a m s)
    (prior : wordAt (bytes a s) (a.b.locator .linuxRV) = a.x.offset)
    (eq : bytes a t = written (bytes a s) (a.b.request .linuxRV) w) :
    View a.b (bytes a t) m ∧ Spill (saveBase a.b) (saved a) (bytes a t) ∧
    wordAt (bytes a t) (a.b.locator .linuxRV) = a.x.offset ∧ wordAt (bytes a t) (a.b.request .linuxRV) = w := by
  have addr : a.b.request .linuxRV = localAt a.b 96 := request_addr a.b
  have store := eq
  rw [addr] at store
  obtain ⟨view,spill⟩ := temp_store e c (t := t) (d := 96) (w := w)
    (by decide) (by decide) (by decide) store
  refine ⟨view,spill,?_,by rw [eq,wordWritten]⟩
  have one := e.geometry.locator.2.1
  have two := e.geometry.request.2.1
  have p : locatorAt .linuxRV = 80 := by rfl
  have q : Geometry.requestAt .linuxRV = 96 := by rfl
  rw [eq,wordPreserved _ _ _ _ (by omega)]
  exact prior

end Quic.OnStreamWrite.RISCV64
