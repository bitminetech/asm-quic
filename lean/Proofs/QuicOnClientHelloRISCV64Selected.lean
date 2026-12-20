import Proofs.QuicOnClientHelloRISCV64SelectionSites

noncomputable section
namespace Quic.OnClientHello.RISCV64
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
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

open Quic.Put24.Contract (Profile)

structure Selected (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (mark : Address) (payload : Wire) (choice : Selection) : Prop where
  exit : ExitAt l a s 1388
  outside : Unpublished .linuxRV a.b (bytes a a.initial) (bytes a s)
  data : ∃ tail, Span a.b (bytes a s) mark (payload ++ tail)
  conn : HasWord s 9 a.b.connection
  tls : HasWord s 18 a.b.tls
  key : HasWord s 22 (keyWord a.b choice)
  group : HasWord s 24 (groupWord choice)
  length : HasWord s 23 (lengthWord choice)
  params : wordAt (bytes a s) (cell .linuxRV a.b 152) = mark ∧
    wordAt (bytes a s) (cell .linuxRV a.b 160) = endOf mark payload

def GroupResult (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (mark : Address) (payload : Wire) : Except Nat Selection → Prop
  | .error code => Rejected a s code
  | .ok choice => Selected l a s mark payload choice

end Quic.OnClientHello.RISCV64
