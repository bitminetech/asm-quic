import Proofs.QuicOnStreamFrameRISCV64LimitBytes
import Proofs.QuicOnStreamFrameLimitPost


noncomputable section
namespace Quic.OnStreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.RISCV64.WordRAM

theorem keepPatch (u : RAMMachine) (v w : Address) :
    RetainsRAM u (patchWord u v w) :=
  RetainsRAM.patchList u v (List.range 8) (fun i => BitVec.setWidth 8 (HShiftRight.hShiftRight w (8 * i)))

theorem Limited.resident (d : Limited a s t) : RetainsRAM s t := by
  have keep : RetainsRAM s (Quic.RxLimits.RISCV64.modifiedMachine
      (limitKey a.input .linuxRV) (limitGuest a s)) := by
    unfold Quic.RxLimits.RISCV64.modifiedMachine
    dsimp only [limitGuest]
    split <;> split
    · exact (((keepPatch _ _ _).trans (keepPatch _ _ _)).trans (keepPatch _ _ _)).trans
        (keepPatch _ _ _)
    · exact (keepPatch _ _ _).trans (keepPatch _ _ _)
    · exact ((keepPatch _ _ _).trans (keepPatch _ _ _)).trans (keepPatch _ _ _)
    · exact keepPatch _ _ _
  intro i hi
  rw [d.memory]
  exact keep _ hi

theorem Limited.effects {m : Bytes} (e : Loaded load a) (k : Limiting a m s)
    (nz : (resolved a.input).offset ≠ 0)
    (same : PeerStream.Registered.Agree a.b.extent (view m a.b.state) (resolved a.input).arena)
    (slot : wordAt m (a.b.output+8) = selected a.input)
    (d : Limited a s t) :
    Framed a t ∧ Spill (saveBase (buffers a)) (saved a) (bytes a t) ∧
    CheckedLimits a.input (bytes a t) := by
  have g := e.geometry
  have eff := d.bytes_eq e nz
  have agree := (k.view.agree g).trans same
  refine ⟨?_,?_,checkLimits a.input g nz agree (k.offsetWord.trans slot) eff⟩
  · have f := k.frame.1
    refine ⟨⟨?_,fun i hi => (f.ram i hi).trans (d.protectedRam.2 i hi),
      f.retains.trans d.resident⟩,?_⟩
    · exact fun j hj => (f.regs j hj).trans
        (d.protectedRam.1 j (fun h => hj (.inl (.inl h))))
    · exact fun v away => (limitKeeps a.input g nz agree eff v away).trans (k.frame.2 v away)
  · intro i hi
    exact (limitSaved a.input g nz agree eff (save_cell e i hi).read).trans (k.spill i hi)

end Quic.OnStreamFrame.RISCV64
