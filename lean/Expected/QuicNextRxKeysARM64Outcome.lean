import Expected.QuicInstallKeysARM64Outcome
import Expected.QuicNextRxKeysARM64Entry
namespace Quic.NextRxKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset)
open Quic.HkdfExtract (within)
open Quic.ExpandLabel.ARM64 (OS)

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
  secretRead : Readable s.mem (source (pointers base s) s.mem.read8) 32
  labelRead : Readable s.mem (base+17343) 7
  tmpWrite : ∀ a, within (inner s) 32 a → s.mem.canWrite a 1 = true
  stackRead : Readable s.mem (inner s-1408) 1408
  stackWrite : ∀ i k, i+k ≤ 1408 → s.mem.canWrite (offset (inner s-1408) i) k = true
  images : ∀ m : Memory, (∀ a, m.perm a = s.mem.perm a) →
    (∀ a, clear s a → m.cells a = s.mem.cells a) → Images os (expandPC base) s m
  codeEnd : (childPC base).toNat+164 ≤ 2^64
  codeFree : ∀ i < 164, clear s (offset (childPC base) i)
  loaded : ∀ t : State, (∀ a, t.mem.perm a = s.mem.perm a) →
    (∀ a, clear s a → t.mem.cells a = s.mem.cells a) → t.sp = inner s →
    Quic.DeriveKeys.ARM64.pointers (childPC base) t = derive (pointers base s) →
      Quic.DeriveKeys.ARM64.HasImage (childPC base) t.mem ∧
      (∀ i < 12, t.mem.canRead (offset (Quic.DeriveKeys.ARM64.stack t) (8*i)) 8 = true) ∧
      (∀ i < 12, t.mem.canWrite (offset (Quic.DeriveKeys.ARM64.stack t) (8*i)) 8 = true) ∧
      t.mem.canWrite (reg t 1+28) 4 = true ∧ Quic.DeriveKeys.ARM64.Grants os (childPC base) t

structure Trace where
  initial : List Event
  rx : Quic.ExpandLabel.ARM64.Trace
  middle : List Event
  tx : Quic.DeriveKeys.ARM64.Trace
  final : List Event

def Update (os : OS) (base : Address) (s t : State) (log : Quic.ExpandLabel.ARM64.Trace) :=
  Quic.ExpandLabel.ARM64.Entry os (expandPC base) s ∧
  Quic.ExpandLabel.ARM64.RunTo os (expandPC base) s t log

def Call (os : OS) (base : Address) (s t : State) (log : Quic.DeriveKeys.ARM64.Trace) :=
  (Quic.DeriveKeys.ARM64.Entry (childPC base) s ∧ Quic.DeriveKeys.ARM64.Grants os (childPC base) s) ∧
  Quic.DeriveKeys.ARM64.RunTo os (childPC base) s t log

def Run (os : OS) (base : Address) (s : State) (log : Trace) : Prop :=
  ∃ a b c d out, Path base s log.initial a ∧ log.initial.length = 20 ∧
    Update os base a b log.rx ∧ Path base b log.middle c ∧ log.middle.length = 3 ∧
    Call os base c d log.tx ∧ Path base d log.final out ∧ log.final.length = 12 ∧
    out.status = .Running ∧ out.pc = reg s 30 ∧ out.sp = s.sp ∧
    reg out 0 = reg s 19 + 1944 ∧
    (∀ r : Fin 11, reg out (BitVec.ofNat 5 (19+r.val)) = reg s (BitVec.ofNat 5 (19+r.val))) ∧
    Post (bottom s) 1680 (pointers base s) s.mem.read8 out.mem.read8

def EqualAt (os : OS) (base : Address) : Prop :=
  ∀ s t, Entry base s ∧ Grants os base s → Entry base t ∧ Grants os base t →
    Public s t → ∃ log, Run os base s log ∧ Run os base t log

end Quic.NextRxKeys.ARM64
