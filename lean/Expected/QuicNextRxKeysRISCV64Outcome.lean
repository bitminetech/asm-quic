import Expected.QuicInstallKeysRISCV64Outcome
import Expected.QuicNextRxKeysRISCV64Entry
noncomputable section
namespace Quic.NextRxKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.NextRxKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}


def Grants (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) :=
  (∀ t, Frame s t (writes p s) → stackPointer t = stack s →
    Quic.ExpandLabel.RISCV64.pointers t = Quic.NextRxKeys.expand (pointers base s) (view p s).byteAt →
    Quic.ExpandLabel.RISCV64.Resources p (expandPC base) t perm) ∧
  ∀ t, Frame s t (writes p s) → stackPointer t = stack s →
    Quic.DeriveKeys.RISCV64.pointers (childPC base) t = derive (pointers base s) →
    Quic.DeriveKeys.RISCV64.Resources p (childPC base) t perm ∧
    Quic.DeriveKeys.RISCV64.Grants p (childPC base) t perm

structure Trace where
  initial : List Event
  rx : Quic.ExpandLabel.RISCV64.Trace
  middle : List Event
  tx : Quic.DeriveKeys.RISCV64.Trace
  final : List Event

def Update (p : Placement) (base : Address) (s t : RAMMachine) (perm : Native.Rights)
    (log : Quic.ExpandLabel.RISCV64.Trace) :=
  Quic.ExpandLabel.RISCV64.Entry p (expandPC base) s perm ∧
  Quic.ExpandLabel.RISCV64.RunTo p (expandPC base) s t perm log

def Call (p : Placement) (base : Address) (s t : RAMMachine) (perm : Native.Rights)
    (log : Quic.DeriveKeys.RISCV64.Trace) :=
  (Quic.DeriveKeys.RISCV64.Entry p (childPC base) s perm ∧
    Quic.DeriveKeys.RISCV64.Grants p (childPC base) s perm) ∧
  Quic.DeriveKeys.RISCV64.RunTo p (childPC base) s t perm log

def Run (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) (log : Trace) :=
  ∃ a b c d out, Path base s log.initial a ∧ log.initial.length ≤ 26 ∧
    Update p base a b perm log.rx ∧ Path base b log.middle c ∧ log.middle.length = 3 ∧
    Call p base c d perm log.tx ∧ Path base d log.final out ∧ log.final.length = 21 ∧
    out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ i < 13, savedGpr out i = savedGpr s i) ∧
    out.regs.get? .x10 = some (dstAt s+48) ∧
    Post (bottom s) 1824 (pointers base s) (view p s).byteAt (view p out).byteAt ∧
    Frame s out (writes p s)

def EqualAt (base : Address) : Prop :=
  ∀ p s t ra rb, Entry p base s ra ∧ Grants p base s ra →
    Entry p base t rb ∧ Grants p base t rb → Public p s t →
    ∃ log, Run p base s ra log ∧ Run p base t rb log

end Quic.NextRxKeys.RISCV64
