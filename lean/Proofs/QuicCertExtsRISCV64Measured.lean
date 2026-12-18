import Proofs.QuicCertExtsRISCV64Pair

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



structure Measured (a : Invocation) (s : RAMMachine) (off pos width stop n : Nat) : Prop where
  ready : Ready a s off (pos+width) n
  limit : HasWord s 20 (BitVec.ofNat 64 stop)
  first : HasWord s 23 (BitVec.ofNat 64 pos)
  widthWord : HasWord s 24 (BitVec.ofNat 64 width)


end Quic.CertExts.RISCV64
