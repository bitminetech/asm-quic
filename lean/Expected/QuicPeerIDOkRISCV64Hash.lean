import Expected.QuicPeerIDOkRISCV64Entry


noncomputable section
namespace Quic.PeerIDOk.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


open Crypto.RISCV64.SailPort

def HashRun (p : Placement) (base : Address) (s t : RAMMachine) (body : List Crypto.RISCV64.Access) (u : RAMMachine) :=
  (∀ a ∈ body, Native.GrantAt (scope p base s t) a) ∧
  Native.FirstReturn t (Native.budget (size p s)) body u ∧
  u.regs.get? .PC = some (offset base 238) ∧ u.regs.get? .x2 = some (stack s) ∧
  (∀ i, 0 < i → i < 13 → savedGpr u i = savedGpr t i) ∧
  Native.Initialized u ∧ Frame t u (inner p s) ∧
  collect (view p u).byteAt (digestPtr s) 32 =
    (EthLib.Cryptography.Hash.Sha256.hash32 (collect (view p t).byteAt (buf s + 24) (size p s)).toByteArray).toList

end Quic.PeerIDOk.RISCV64
