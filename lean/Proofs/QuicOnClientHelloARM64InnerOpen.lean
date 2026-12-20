import Proofs.QuicOnClientHelloListHeader
import Proofs.QuicOnClientHelloARM64InnerFit

namespace Quic.OnClientHello.ARM64.Inner
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire)
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

open Arm64

def fitPC : ListHeader → Nat
  | .versions => 976
  | .groups => 1172
  | .shares => 1380

def endPC : ListHeader → Nat
  | .versions => 988
  | .groups => 1184
  | .shares => 1392

def loopPC : ListHeader → Nat
  | .versions => 988
  | .groups => 1184
  | .shares => 1392

abbrev EntriesAt (a : Invocation os) := Checked a

end Quic.OnClientHello.ARM64.Inner
