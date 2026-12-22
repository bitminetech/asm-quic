import Expected.QuicDeriveSecretARM64Entry
import Expected.QuicDeriveSecretARM64Invoke
namespace Quic.DeriveSecret.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset region)
open Quic.HkdfExtract (within atByte)
open Quic.ExpandLabel.ARM64 (OS)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {base delta a p : Address} {s t u : State} {os : OS}

open Crypto.HMACSHA256.ARM64 (programAt routineAddress shaAddress localBodies)
open Quic.ExpandLabel.ARM64 (win hmacPC copyPC Readable)

def clear (s : State) (a : Address) :=
  free s a ∧ ¬region (tls s) 616 32 a ∧ ¬within (reg s 3) 32 a

/-- The loader supplies the instruction images in ordinary memory. Each
image remains loaded when only the private stack and digest change. -/
structure Images (os : OS) (b : Address) (s : State) (m : Memory) : Prop where
  codeEnd : b.toNat + 568 ≤ 2^64
  code : Quic.ExpandLabel.ARM64.HasImage (win os) b m
  codeFree : ∀ i < 568, clear s (offset b i)
  copyExtent : (copyPC b).toNat + 56 ≤ 2^64
  copyLoaded : Quic.Copy.ARM64.HasImage (copyPC b) m
  copyFree : ∀ i < 56, clear s (offset (copyPC b) i)
  shaExtent : (shaAddress (hmacPC (win os) b)).toNat + 896 ≤ 2^64
  shaLoaded : (Crypto.ARM64.Imported.program (shaAddress (hmacPC (win os) b))).CodeLoaded m
  shaFree : ∀ p, within (shaAddress (hmacPC (win os) b)) 896 p → clear s p
  crypto : ∀ r ∈ localBodies, let pc := routineAddress (hmacPC (win os) b) r
    pc.toNat + r.image.size ≤ 2^64 ∧ (programAt r pc).CodeLoaded m ∧
      ∀ i < r.image.size, clear s (offset pc i)

structure Grants (os : OS) (base : Address) (s : State) : Prop where
  secretRead : Readable s.mem (reg s 0) 32
  labelRead : Readable s.mem (reg s 1) (reg s 2).toNat
  digestRead : Readable s.mem (tls s + 616) 32
  outputWrite : ∀ a, within (reg s 3) 32 a → s.mem.canWrite a 1 = true
  stackRead : Readable s.mem (bottom s) 1408
  stackWrite : ∀ i k, i+k ≤ 1408 → s.mem.canWrite (offset (bottom s) i) k = true
  loaded : ∀ m : Memory, (∀ a, m.perm a = s.mem.perm a) →
    (∀ a, free s a → ¬region (tls s) 616 32 a → m.cells a = s.mem.cells a) →
    Images os (expandPC base) s m

structure Trace where
  initial : List Event
  beforeHash : List Observation
  sha : List Crypto.ARM64.Imported.InstructionObservation
  afterHash : List Observation
  setup : List Event
  expand : Quic.ExpandLabel.ARM64.Trace
  final : List Event

def Run (os : OS) (base delta : Address) (s : State) (log : Trace) : Prop :=
  ∃ a t u v out, Path base s log.initial a ∧ log.initial.length = 13 ∧
    Native.Entry (hashPC base) delta a ∧ Native.countAt a = count s ∧
    Quic.MessageHash.ARM64.RunTo (hashPC base) delta a t log.beforeHash log.sha log.afterHash ∧
    Path base t log.setup u ∧ log.setup.length = 8 ∧
    Quic.ExpandLabel.ARM64.Entry os (expandPC base) u ∧
    Quic.ExpandLabel.ARM64.RunTo os (expandPC base) u v log.expand ∧
    Path base v log.final out ∧ log.final.length = 7 ∧
    out.status = .Running ∧ out.pc = reg s 30 ∧ out.sp = s.sp ∧ reg out 0 = reg s 3 + 32 ∧
    (∀ r : Fin 11, reg out (BitVec.ofNat 5 (19+r.val)) = reg s (BitVec.ofNat 5 (19+r.val))) ∧
    Post (bottom s) 1504 (pointers s) (count s) s.mem.read8 out.mem.read8

def EqualAt (os : OS) (base delta : Address) : Prop :=
  ∀ s t, Entry base delta s ∧ Grants os base s → Entry base delta t ∧ Grants os base t →
    Public s t → ∃ log, Run os base delta s log ∧ Run os base delta t log

end Quic.DeriveSecret.ARM64
