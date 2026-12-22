import Expected.QuicReseedRISCV64Entry


noncomputable section
namespace Quic.Reseed.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Reseed.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


open Crypto.RISCV64.SailPort

def HashRun (p : Placement) (base : Address) (s t : RAMMachine) (body : List Crypto.RISCV64.Access) (u : RAMMachine) :=
  (∀ a ∈ body, Native.GrantAt (scope p base s t) a) ∧
  Native.FirstReturn t (Native.budget 64) body u ∧
  u.regs.get? .PC = some (offset base 102) ∧ u.regs.get? .x2 = some (stack s) ∧
  Updated (view p s).byteAt (view p u).byteAt (key s) (entropy s) ∧
  Frame t u (inner p s)

def Run (p : Placement) (base : Address) (s : RAMMachine)
    (before : List Event) (body : List Crypto.RISCV64.Access) (after : List Event) :=
  ∃ t u out, Path base s before t ∧ before.length = 39 ∧
    HashRun p base s t body u ∧ Path base u after out ∧ after.length = 15 ∧
    out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ i < 13, savedGpr out i = savedGpr s i) ∧
    Updated (view p s).byteAt (view p out).byteAt (key s) (entropy s) ∧
    Frame s out (writes p s)

def EqualAt (base : Address) :=
  ∀ p s t r q, Entry p base s r → Entry p base t q → Public s t →
    ∃ before body after, Run p base s before body after ∧ Run p base t before body after

end Quic.Reseed.RISCV64
