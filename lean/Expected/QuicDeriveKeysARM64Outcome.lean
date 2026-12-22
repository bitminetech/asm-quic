import Expected.QuicDeriveKeysARM64Entry
namespace Quic.DeriveKeys.ARM64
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
  labelRead : ∀ k : Part, Readable s.mem (atByte (base+4782) k.literal) k.label.length
  outputWrite : ∀ a, within (reg s 1) 48 a → s.mem.canWrite a 1 = true
  stackRead : Readable s.mem (bottom s) 1408
  stackWrite : ∀ i k, i+k ≤ 1408 → s.mem.canWrite (offset (bottom s) i) k = true
  loaded : ∀ m : Memory, (∀ a, m.perm a = s.mem.perm a) →
    (∀ a, clear s a → m.cells a = s.mem.cells a) → Images os (expandPC base) s m

structure Trace where
  initial : List Event
  key : Quic.ExpandLabel.ARM64.Trace
  middle : List Event
  iv : Quic.ExpandLabel.ARM64.Trace
  last : List Event
  hp : Quic.ExpandLabel.ARM64.Trace
  final : List Event

def Call (os : OS) (base : Address) (s t : State) (log : Quic.ExpandLabel.ARM64.Trace) :=
  Quic.ExpandLabel.ARM64.Entry os (expandPC base) s ∧
  Quic.ExpandLabel.ARM64.RunTo os (expandPC base) s t log

def Run (os : OS) (base : Address) (s : State) (log : Trace) : Prop :=
  ∃ a b c d e f out, Path base s log.initial a ∧ log.initial.length = 17 ∧
    Call os base a b log.key ∧ Path base b log.middle c ∧ log.middle.length = 8 ∧
    Call os base c d log.iv ∧ Path base d log.last e ∧ log.last.length = 9 ∧
    Call os base e f log.hp ∧ Path base f log.final out ∧ log.final.length = 7 ∧
    out.status = .Running ∧ out.pc = reg s 30 ∧ out.sp = s.sp ∧ reg out 0 = reg s 1 + 48 ∧
    (∀ r : Fin 11, reg out (BitVec.ofNat 5 (19+r.val)) = reg s (BitVec.ofNat 5 (19+r.val))) ∧
    Post (bottom s) 1504 (pointers base s) s.mem.read8 out.mem.read8

def EqualAt (os : OS) (base : Address) : Prop :=
  ∀ s t, Entry base s ∧ Grants os base s → Entry base t ∧ Grants os base t →
    Public s t → ∃ log, Run os base s log ∧ Run os base t log

end Quic.DeriveKeys.ARM64
