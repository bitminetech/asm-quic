import Expected.QuicPeerIDOkRISCV64Hash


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

def Run (p : Placement) (base : Address) (s : RAMMachine)
    (before : List Event) (body : List Crypto.RISCV64.Access) (after : List Event) :=
  ∃ t u out, Path base s before t ∧ before.length ≤ 256 ∧
    (if size p s ≤ 42 then body = [] ∧ u = t else HashRun p base s t body u) ∧
    Path base u after out ∧ after.length ≤ 512 ∧
    out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ i < 13, savedGpr out i = savedGpr s i) ∧
    out.regs.get? .x10 = some (result (view p s).byteAt (tls s) (size p s) (idExtent p s)) ∧
    Frame s out (writes p s)

def EqualAt (base : Address) :=
  ∀ p s t r q, Entry p base s r → Entry p base t q → Public p s t →
    ∃ before body after, Run p base s before body after ∧ Run p base t before body after

end Quic.PeerIDOk.RISCV64
