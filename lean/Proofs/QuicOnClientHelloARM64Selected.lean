import Proofs.QuicOnClientHelloARM64SelectionSites

namespace Quic.OnClientHello.ARM64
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
open Arm64
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

open Quic.Put24.Contract (Profile)

structure Selected (a : Invocation os) (s : Arm64.State) (mark : Address) (payload : Wire) (choice : Selection) : Prop where
  exit : ExitAt a s 1944
  outside : Unpublished os.profile a.b (bytes a.initial.mem) (bytes s.mem)
  data : ∃ tail, Span a.b (bytes s.mem) mark (payload ++ tail)
  conn : reg s 19 = a.b.connection
  tls : reg s 20 = a.b.tls
  key : reg s 24 = keyWord a.b choice
  group : reg s 26 = groupWord choice
  length : reg s 25 = lengthWord choice
  params : wordAt (bytes s.mem) (cell os.profile a.b 40) = mark ∧
    wordAt (bytes s.mem) (cell os.profile a.b 48) = endOf mark payload

def GroupResult (a : Invocation os) (s : Arm64.State) (mark : Address) (payload : Wire) : Except Nat Selection → Prop
  | .error code => Rejected a s code
  | .ok choice => Selected a s mark payload choice

end Quic.OnClientHello.ARM64
