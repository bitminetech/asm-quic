import Expected.QuicRandomRISCV64Entry


noncomputable section
namespace Quic.Random.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Random.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


open Crypto.RISCV64.SailPort

def rd (p : Placement) (s : RAMMachine) (a : Address) := mappedBytes (view p s) a 8

structure Head (p : Placement) (base : Address) (s : RAMMachine) (off n : Nat) (t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (offset base 32)
  sp : t.regs.get? .x2 = some (stack s)
  bp : t.regs.get? .x25 = some (node s)
  cur : t.regs.get? .x18 = some (offset (dst s) off)
  rem : t.regs.get? .x19 = some (BitVec.ofNat 64 n)
  extent : off+n = size s
  init : Native.Initialized t
  frame : Frame s t (writes p s)
  slots : ∀ i < 13, rd p t (offset (stack s) (8 * i)) = (savedGpr s i).getD 0

structure Round where
  input : List Event
  sha : List Crypto.RISCV64.Access
  tail : List Event

def HashRun (p : Placement) (base : Address) (s t : RAMMachine) (body : List Crypto.RISCV64.Access) (u : RAMMachine) :=
  (∀ a ∈ body, Native.GrantAt (scope p base s t) a) ∧
  Native.FirstReturn t (Native.budget 40) body u ∧
  u.regs.get? .PC = some (offset base 96) ∧ u.regs.get? .x2 = some (stack s) ∧
  (∀ i, 0 < i → i < 13 → savedGpr u i = savedGpr t i) ∧
  Native.Initialized u ∧ Frame t u (inner p s) ∧
  collect (view p u).byteAt (digestPtr s) 32 =
    (EthLib.Cryptography.Hash.Sha256.hash32 (collect (view p t).byteAt (buf s + 24) 40).toByteArray).toList

def Pass (p : Placement) (base : Address) (s t : RAMMachine) (log : Round) (u : RAMMachine) :=
  ∃ a b, Path base t log.input a ∧ log.input.length = 22 ∧
    HashRun p base s a log.sha b ∧ Path base b log.tail u ∧ log.tail.length ≤ 260

def model (p : Placement) (base : Address) (s : RAMMachine) : Loop RAMMachine Round where
  key := collect (view p s).byteAt (key s) 32
  count t := rd p t (counter s)
  byte t i := UInt8.ofBitVec ((view p t).byteAt (offset (dst s) i))
  head := Head p base s
  pass := Pass p base s

def Run (p : Placement) (base : Address) (s : RAMMachine)
    (before : List Event) (body : List Round) (after : List Event) :=
  ∃ t u out, Path base s before t ∧ before.length = 16 ∧
    (model p base s).Runs t body u ∧ body.length = (size s+31)/32 ∧
    Path base u after out ∧ after.length = 16 ∧
    out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ i < 13, savedGpr out i = savedGpr s i) ∧
    Effect (view p s).byteAt (view p out).byteAt (rd p s) (rd p out) (key s) (dst s) (size s) ∧
    Frame s out (writes p s)

def EqualAt (base : Address) :=
  ∀ p s t r q, Entry p base s r → Entry p base t q → Public s t →
    ∃ before body after, Run p base s before body after ∧ Run p base t before body after

end Quic.Random.RISCV64
