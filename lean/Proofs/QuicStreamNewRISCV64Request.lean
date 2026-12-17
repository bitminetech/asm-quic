import Proofs.QuicStreamNewRequest
import Proofs.QuicStreamNewRISCV64Connect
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

def request (a : Invocation) := requestBytes (bytes a a.initial) (buffers a)

theorem request_word (e : Loaded load a) (f : Framed a s) {d : Nat} (fit : d + 8 ≤ 24) :
    mappedBytes (mapping a s) ((buffers a).offset + BitVec.ofNat 64 d) 8 = BitVec.ofNat 64 (readLE (request a) d 8) := by
  have ok := subvalid e.geometry.offsetValid (e.geometry.requestInside fit)
  rw [mappedWord ok (show bytes a s = bytes a s from rfl)]
  exact e.geometry.requestWord fit f.2

theorem offset_input (e : Loaded load a) (f : Framed a s) :
    mappedBytes (mapping a s) (buffers a).offset 8 = BitVec.ofNat 64 a.input.layout.base.conn := by
  have h := request_word e f (d := 0) (by decide)
  have k := Resources.connectionWord (p := buffers a) (mem := bytes a a.initial) a.input
  unfold request at h
  rw [k] at h
  rw [show (buffers a).offset + BitVec.ofNat 64 0 = (buffers a).offset by simp] at h
  exact h

end Quic.StreamNew.RISCV64
