import Expected.QuicDeriveKeysRISCV64Entry
import Expected.QuicDeriveSecretRISCV64Api
import Expected.QuicMessageHashRISCV64Outcome
noncomputable section
namespace Quic.DeriveKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.DeriveKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


def Grants (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) :=
  ∀ (k : Part) t, Frame s t (writes p s) → stackPointer t = stack s →
    Quic.ExpandLabel.RISCV64.pointers t = args (pointers base s) k →
    Quic.ExpandLabel.RISCV64.Resources p (expandPC base) t perm

structure Trace where
  initial : List Event
  key : Quic.ExpandLabel.RISCV64.Trace
  middle : List Event
  iv : Quic.ExpandLabel.RISCV64.Trace
  last : List Event
  hp : Quic.ExpandLabel.RISCV64.Trace
  final : List Event

def Call (p : Placement) (base : Address) (s t : RAMMachine) (perm : Native.Rights)
    (log : Quic.ExpandLabel.RISCV64.Trace) :=
  Quic.ExpandLabel.RISCV64.Entry p (expandPC base) s perm ∧
  Quic.ExpandLabel.RISCV64.RunTo p (expandPC base) s t perm log

def Run (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) (log : Trace) :=
  ∃ a b c d e f out, Path base s log.initial a ∧ log.initial.length = 25 ∧
    Call p base a b perm log.key ∧ Path base b log.middle c ∧ log.middle.length = 9 ∧
    Call p base c d perm log.iv ∧ Path base d log.last e ∧ log.last.length = 10 ∧
    Call p base e f perm log.hp ∧ Path base f log.final out ∧ log.final.length = 15 ∧
    out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ i < 13, savedGpr out i = savedGpr s i) ∧
    out.regs.get? .x10 = some (dstPtr s+48) ∧
    Post (bottom s) 1632 (pointers base s) (view p s).byteAt (view p out).byteAt ∧
    Frame s out (writes p s)

def EqualAt (base : Address) : Prop :=
  ∀ p s t ra rb, Entry p base s ra ∧ Grants p base s ra →
    Entry p base t rb ∧ Grants p base t rb → Public s t →
    ∃ log, Run p base s ra log ∧ Run p base t rb log

end Quic.DeriveKeys.RISCV64
