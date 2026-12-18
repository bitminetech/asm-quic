import Proofs.QuicCertExtsRISCV64Return
import Proofs.QuicCertExtsWorkspace
import Expected.QuicCertExtsRISCV64Machine

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem protectedSaves (e : Loaded load a) :
    Protects .linuxRV (buffers a) (saveBase (buffers a)) (saved a) := by
  intro j hj
  rw [save_address e j hj]
  left
  change j < 13 at hj
  have eq : ((buffers a).stage .linuxRV).toNat = (frameBase (buffers a)).toNat + 112 := by
    rw [frame_eq _]
    have fits : 112+1 ≤ Registered.frame .linuxRV := by decide
    have off := Quic.HeapAlloc.Registered.offset_nat e.geometry.frameValid (w := 1) fits (by decide)
    exact off
  have sz : Quic.Put24.Contract.Profile.stack .linuxRV = 0 := by rfl
  rw [workStart,eq,sz,saveBase]
  omega

abbrev Bank (a : Invocation) (m : Bytes) :=
  Retained .linuxRV (buffers a) (saveBase (buffers a)) (saved a) (original a) m

theorem bank_update (e : Loaded load a) {m q : Bytes} (h : Bank a m)
    (delta : LocalChange .linuxRV (buffers a) m q) : Bank a q :=
  h.update e.geometry (protectedSaves e) delta

end Quic.CertExts.RISCV64
