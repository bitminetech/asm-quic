import Expected.QuicExpandLabelRISCV64Entry
noncomputable section
namespace Quic.ExpandLabel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.ExpandLabel.Registered
open Quic.HkdfExtract (within atByte Stack)
open Quic.HkdfExtract.RISCV64 (Run)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false


structure Trace where
  before : List Event
  expand : List (List Crypto.RISCV64.Access)
  after : List Event

def Exit (p : Placement) (s out : RAMMachine) :=
  out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
  (∀ i < 13, savedGpr out i = savedGpr s i) ∧ out.regs.get? .x10 = some (atByte (pointers s).dst (pointers s).length.toNat) ∧
  Frame s out (writes p s) ∧
  Post (bottom s) 1520 (pointers s) (view p s).byteAt (view p out).byteAt

def Executes (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) (trace : Trace) :=
  ∃ t u out, Path base s trace.before t ∧ Run t trace.expand u ∧
    (∀ row ∈ trace.expand, ∀ a ∈ row, Native.GrantAt (scope p base s t perm) a) ∧
    Path base u trace.after out ∧ Exit p s out ∧
    trace.before.length ≤ 792 ∧ trace.expand.length ≤ 90000 ∧ trace.after.length ≤ 488

def EqualAt (p : Placement) (base : Address) :=
  ∀ s t l r, Entry p base s l → Entry p base t r → Public p s t →
    ∃ trace, Executes p base s l trace ∧ Executes p base t r trace

end Quic.ExpandLabel.RISCV64
