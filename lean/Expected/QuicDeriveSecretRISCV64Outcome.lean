import Expected.QuicMessageHashRISCV64Outcome
import Expected.QuicDeriveSecretRISCV64Entry
import Expected.QuicDeriveSecretRISCV64Api

noncomputable section
namespace Quic.DeriveSecret.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.DeriveSecret.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.MessageHash.RISCV64 (RunTo)

def Grants (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) :=
  ∀ t, Frame s t (writes p s) → stackPointer t = stack s →
    Quic.ExpandLabel.RISCV64.pointers t = expandArgs (pointers s) →
    Quic.ExpandLabel.RISCV64.Resources p (expandPC base) t perm

structure Trace where
  initial : List Event
  beforeHash : List Observation
  sha : List Crypto.RISCV64.Access
  afterHash : List Observation
  setup : List Event
  expand : Quic.ExpandLabel.RISCV64.Trace
  final : List Event

def Run (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) (log : Trace) :=
  ∃ a t u v out, Path base s log.initial a ∧ log.initial.length = 20 ∧
    Native.Entry p (hashPC base) a perm ∧ Native.countAt p a = count p s ∧
    RunTo p (hashPC base) a t log.beforeHash log.sha log.afterHash ∧
    Path base t log.setup u ∧ log.setup.length = 8 ∧
    Quic.ExpandLabel.RISCV64.Entry p (expandPC base) u perm ∧
    Quic.ExpandLabel.RISCV64.RunTo p (expandPC base) u v perm log.expand ∧
    Path base v log.final out ∧ log.final.length = 15 ∧
    out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ i < 13, savedGpr out i = savedGpr s i) ∧
    out.regs.get? .x10 = some ((pointers s).dst + 32) ∧
    Post (bottom s) 1632 (pointers s) (count p s) (view p s).byteAt (view p out).byteAt ∧
    Frame s out (writes p s)

def EqualAt (base : Address) : Prop :=
  ∀ p s t ra rb, Entry p base s ra ∧ Grants p base s ra →
    Entry p base t rb ∧ Grants p base t rb → Public p s t →
    ∃ log, Run p base s ra log ∧ Run p base t rb log

end Quic.DeriveSecret.RISCV64
