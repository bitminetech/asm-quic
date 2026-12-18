import Proofs.QuicOnStreamWriteRISCV64Chain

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
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

structure Restorable (a : Invocation) (m : Bytes) (s : RAMMachine) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes a s) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes a s)
  sp : HasWord s 2 (frameBase (buffers a))

variable {m : Bytes}

theorem Control.restorable (c : Control a m s) : Restorable a m s :=
  ⟨c.frame,c.view,c.spill,c.sp⟩

theorem error_addr (b : Buffers) :
    b.error .linuxRV = frameBase b + 88 := by
  rw [Geometry.error_eq,← frame_eq b]
  rfl

theorem error_cell (e : Loaded load a) : Cell .linuxRV a.b (a.b.error .linuxRV) :=
  ⟨Geometry.inStack e.geometry.error.1,e.geometry.error.1,
    subvalid e.geometry.scratch e.geometry.error.1,e.geometry.error.2.2⟩

theorem error_store (e : Loaded load a) (c : Control a m s)
    (slot : wordAt (bytes a s) (a.b.locator .linuxRV) = a.x.offset)
    (eq : bytes a t = written (bytes a s) (a.b.error .linuxRV) 0) :
    View a.b (bytes a t) m ∧ Spill (saveBase a.b) (saved a) (bytes a t) ∧
    wordAt (bytes a t) (a.b.locator .linuxRV) = a.x.offset ∧ wordAt (bytes a t) (a.b.error .linuxRV) = 0 := by
  have pos := e.geometry.error.2.1
  have idx := e.geometry.locator.2.1
  have er : Geometry.errorAt .linuxRV = 88 := by rfl
  have ix : locatorAt .linuxRV = 80 := by rfl
  rw [eq]
  refine ⟨c.view.stack e.geometry (error_cell e).read _,?_,?_,wordWritten _ _ _⟩
  · intro j hj
    have addr := saved_position e j hj
    change j < 10 at hj
    rw [wordPreserved _ _ _ _ (by omega)]
    exact c.spill j hj
  · rw [wordPreserved _ _ _ _ (by omega)]
    exact slot

structure ResetReady (a : Invocation) (s : RAMMachine) : Prop where
  frame : Framed a s
  view : View a.b (bytes a s) (original a)
  spill : Spill (saveBase a.b) (saved a) (bytes a s)
  slot : wordAt (bytes a s) (a.b.locator .linuxRV) = a.x.offset
  zero : wordAt (bytes a s) (a.b.error .linuxRV) = 0
  pc : s.regs.get? .PC = some a.b.reset
  link : s.regs.get? .x1 = some (a.b.entry + 216)
  state : HasWord s 10 (a.b.state)
  offset : HasWord s 11 (a.b.locator .linuxRV)
  error : HasWord s 12 (a.b.error .linuxRV)
  sp : HasWord s 2 (frameBase (buffers a))

end Quic.OnStreamWrite.RISCV64
