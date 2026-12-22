import Expected.QuicFinishedMacRISCV64Supply

noncomputable section
namespace Quic.FinishedMac.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.FinishedMac.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



def Exit (p : Placement) (base : Address) (s out : RAMMachine) :=
  out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
  (∀ i < 13, savedGpr out i = savedGpr s i) ∧ out.regs.get? .x10 = some 0 ∧
  Frame s out (writes p s) ∧
  Post (bottom s) 1920 (pointers base s) (count p s) (view p s).byteAt (view p out).byteAt

structure Trace where
  initial : List Event
  expand : Quic.ExpandLabel.RISCV64.Trace
  setup : List Event
  beforeHash : List Observation
  sha : List Crypto.RISCV64.Access
  afterHash : List Observation
  transfer : List Event
  copy : List Quic.Copy.RISCV64.Event
  prepare : List Event
  hmac : List (List Crypto.RISCV64.Access)
  final : List Event

def Run (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) (log : Trace) : Prop :=
  ∃ a b c d f g h i out,
    Path base s log.initial a ∧ log.initial.length = 36 ∧
    Quic.ExpandLabel.RISCV64.Entry p (expandPC base) a perm ∧
    Quic.ExpandLabel.RISCV64.RunTo p (expandPC base) a b perm log.expand ∧
    Path base b log.setup c ∧ log.setup.length = 2 ∧
    Native.Entry p (hashPC base) c perm ∧ Native.countAt p c = count p s ∧
    Quic.MessageHash.RISCV64.RunTo p (hashPC base) c d log.beforeHash log.sha log.afterHash ∧
    Path base d log.transfer f ∧ log.transfer.length = 11 ∧
    Quic.Copy.RISCV64.ObservedReplay f log.copy g ∧ log.copy.length = 37 ∧
    Path base g log.prepare h ∧ log.prepare.length = 9 ∧
    Quic.HkdfExtract.RISCV64.Run h log.hmac i ∧ log.hmac.length ≤ 21545 ∧
    (∀ row ∈ log.hmac, ∀ a ∈ row, Native.GrantAt (scope p base s h perm) a) ∧
    Path base i log.final out ∧ log.final.length = 15 ∧ Exit p base s out

def EqualAt (base : Address) : Prop :=
  ∀ p s t ra rb, Entry p base s ra ∧ Grants p base s ra →
    Entry p base t rb ∧ Grants p base t rb → Public p s t →
    ∃ log, Run p base s ra log ∧ Run p base t rb log

end Quic.FinishedMac.RISCV64
