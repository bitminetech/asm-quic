import Expected.QuicMessageHashRISCV64Entry

noncomputable section
namespace Quic.MessageHash.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.MessageHash.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Crypto.RISCV64 Crypto.RISCV64.SailPort

def RunTo (p : Placement) (base : Addr) (m out : Machine) (pre : List Observation)
    (body : List Access) (post : List Observation) : Prop :=
  ∃ c t, ObservedReplay .current base m pre c ∧ pre.length = 17 ∧
    (∀ a ∈ body, Native.GrantAt (Native.scope p base m) a) ∧
    Native.FirstReturn c (Native.budget (Native.countAt p m)) body t ∧
    ObservedReplay .current base t post out ∧ post.length = 15 ∧
    out.regs.get? .PC = some (link m) ∧ out.regs.get? .x2 = m.regs.get? .x2 ∧
    out.regs.get? .x10 = some 0 ∧ (∀ i < 13, savedGpr out i = savedGpr m i) ∧
    dataBytes p out (tlsPointer m + 616) 32 = (digest p m (tlsPointer m + 704)).toList ∧
    Quic.TlsHash.RISCV64.Frame m out (allowedWrites p m)


structure Trace where
  prefixEvents : List Event
  beforeHash : List Observation
  sha : List Access
  afterHash : List Observation
  suffixEvents : List Event

def Run (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) (log : Trace) : Prop :=
  ∃ a t out, Path base s log.prefixEvents a ∧ log.prefixEvents.length = 16 ∧
    Native.Entry p (hashPC base) a perm ∧ Native.countAt p a = count p s ∧
    RunTo p (hashPC base) a t log.beforeHash log.sha log.afterHash ∧
    Path base t log.suffixEvents out ∧ log.suffixEvents.length = 261 ∧
    out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ i < 13, savedGpr out i = savedGpr s i) ∧
    Effect (view p s).byteAt (view p out).byteAt (tls s) (count p s) ∧
    Quic.TlsHash.RISCV64.Frame s out (writes p s)

def EqualAt (base : Address) : Prop :=
  ∀ p s t rightsA rightsB, Entry p base s rightsA → Entry p base t rightsB → Public p s t →
    ∃ log, Run p base s rightsA log ∧ Run p base t rightsB log

end Quic.MessageHash.RISCV64
