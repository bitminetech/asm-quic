import Proofs.QuicOnClientHelloListHeader
import Proofs.QuicOnClientHelloRISCV64InnerFit

noncomputable section
namespace Quic.OnClientHello.RISCV64.Inner
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

def fitPC : ListHeader → Nat
  | .versions => 678
  | .groups => 816
  | .shares => 962

def endPC : ListHeader → Nat
  | .versions => 686
  | .groups => 824
  | .shares => 970

def loopPC : ListHeader → Nat
  | .versions => 686
  | .groups => 824
  | .shares => 970

abbrev EntriesAt := Checked

end Quic.OnClientHello.RISCV64.Inner
