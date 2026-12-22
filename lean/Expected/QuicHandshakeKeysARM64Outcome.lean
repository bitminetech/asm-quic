import Expected.QuicAppKeysARM64Outcome
import Expected.QuicHandshakeKeysARM64Entry

namespace Quic.HkdfExtract.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Crypto.HMACSHA256.ARM64 (programAt routineAddress shaAddress localBodies)

structure Environment (os : OS) (base : Address) (s : State) : Prop where
  sourceRead : ∀ a, (a = reg s 0 ∨ a = reg s 1) → a ≠ 0 → Readable s.mem a 32
  outputWrite : ∀ a, within (reg s 2) 32 a → s.mem.canWrite a 1 = true
  codeEnd : base.toNat + 420 ≤ 2^64
  code : HasImage (win os) base s.mem
  codeFree : ∀ i < 420, free s (offset base i)
  copyExtent : (copyPC base).toNat + 56 ≤ 2^64
  copyLoaded : Quic.Copy.ARM64.HasImage (copyPC base) s.mem
  copyFree : ∀ i < 56, free s (offset (copyPC base) i)
  zeroExtent : (zeroPC base).toNat + 48 ≤ 2^64
  zeroLoaded : Quic.Zero.ARM64.HasImage (zeroPC base) s.mem
  zeroFree : ∀ i < 48, free s (offset (zeroPC base) i)
  stackRead : Readable s.mem (s.sp-1200) 1200
  stackWrite : ∀ i k, i+k ≤ 1200 → s.mem.canWrite (offset (s.sp-1200) i) k = true
  shaExtent : (shaAddress (hmacPC (win os) base)).toNat + 896 ≤ 2^64
  shaLoaded : (Crypto.ARM64.Imported.program (shaAddress (hmacPC (win os) base))).CodeLoaded s.mem
  shaFree : ∀ p, within (shaAddress (hmacPC (win os) base)) 896 p → free s p
  crypto : ∀ r ∈ localBodies, let pc := routineAddress (hmacPC (win os) base) r
    pc.toNat + r.image.size ≤ 2^64 ∧ (programAt r pc).CodeLoaded s.mem ∧
      ∀ i < r.image.size, free s (offset pc i)

end Quic.HkdfExtract.ARM64

namespace Quic.ExpandLabel.ARM64
open Quic.HkdfExtract
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Crypto.HMACSHA256.ARM64 (programAt routineAddress shaAddress localBodies)

structure Environment (os : OS) (base : Address) (s : State) : Prop where
  secretRead : Readable s.mem (reg s 0) 32
  labelRead : Readable s.mem (reg s 1) (reg s 2).toNat
  contextRead : Readable s.mem (reg s 3) (reg s 4).toNat
  outputWrite : ∀ a, within (reg s 6) (reg s 5).toNat a → s.mem.canWrite a 1 = true
  codeEnd : base.toNat + 568 ≤ 2^64
  code : HasImage (win os) base s.mem
  codeFree : ∀ i < 568, free s (offset base i)
  copyExtent : (copyPC base).toNat + 56 ≤ 2^64
  copyLoaded : Quic.Copy.ARM64.HasImage (copyPC base) s.mem
  copyFree : ∀ i < 56, free s (offset (copyPC base) i)
  stackRead : Readable s.mem (s.sp-1408) 1408
  stackWrite : ∀ i k, i+k ≤ 1408 → s.mem.canWrite (offset (s.sp-1408) i) k = true
  shaExtent : (shaAddress (hmacPC (win os) base)).toNat + 896 ≤ 2^64
  shaLoaded : (Crypto.ARM64.Imported.program (shaAddress (hmacPC (win os) base))).CodeLoaded s.mem
  shaFree : ∀ p, within (shaAddress (hmacPC (win os) base)) 896 p → free s p
  crypto : ∀ r ∈ localBodies, let pc := routineAddress (hmacPC (win os) base) r
    pc.toNat + r.image.size ≤ 2^64 ∧ (programAt r pc).CodeLoaded s.mem ∧
      ∀ i < r.image.size, free s (offset pc i)

end Quic.ExpandLabel.ARM64

namespace Quic.HandshakeKeys.ARM64
open Arm64 Quic.Baseline
open Quic.ExpandLabel.ARM64 (OS)
open Quic.HeapFree.Registered (Event)

def Available (s t : State) :=
  (∀ a, t.mem.perm a = s.mem.perm a) ∧ (∀ a, clear s a → t.mem.cells a = s.mem.cells a) ∧
  t.sp = stack s ∧ t.status = .Running ∧ reg t 19 = reg s 19 ∧ reg t 20 = reg s 20

structure Grants (os : OS) (base delta : Address) (s : State) : Prop where
  secrets : ∀ t, Available s t → ∀ d, Quic.DeriveSecret.ARM64.pointers t = derive (pointers base s) d →
    Quic.DeriveSecret.ARM64.Environment (secretPC base) delta t ∧
    Quic.DeriveSecret.ARM64.Grants os (secretPC base) t
  install : ∀ t, Available s t → Quic.InstallKeys.ARM64.pointers (installPC base) t = pair (pointers base s) →
    Quic.InstallKeys.ARM64.Environment (installPC base) t ∧ Quic.InstallKeys.ARM64.Grants os (installPC base) t
  extract : ∀ t, Available s t →
    (Quic.HkdfExtract.ARM64.pointers t = initial (pointers base s) ∨
      Quic.HkdfExtract.ARM64.pointers t = finalArgs (pointers base s)) →
    Quic.HkdfExtract.ARM64.Environment os (extractPC base) t
  expand : ∀ t, Available s t → Quic.ExpandLabel.ARM64.pointers t = expandArgs (pointers base s) →
    Quic.ExpandLabel.ARM64.Environment os (expandPC base) t

structure Trace where
  initial : List Event
  start : Quic.HkdfExtract.ARM64.Trace
  prepare : List Event
  client : Quic.DeriveSecret.ARM64.Trace
  middle : List Event
  server : Quic.DeriveSecret.ARM64.Trace
  setup : List Event
  keys : Quic.InstallKeys.ARM64.Trace
  last : List Event
  expand : Quic.ExpandLabel.ARM64.Trace
  done : List Event
  master : Quic.HkdfExtract.ARM64.Trace
  final : List Event

def Secret (os : OS) (base delta : Address) (s t : State) (log : Quic.DeriveSecret.ARM64.Trace) :=
  (Quic.DeriveSecret.ARM64.Entry (secretPC base) delta s ∧ Quic.DeriveSecret.ARM64.Grants os (secretPC base) s) ∧
    Quic.DeriveSecret.ARM64.RunTo os (secretPC base) delta s t log

def Install (os : OS) (base : Address) (s t : State) (log : Quic.InstallKeys.ARM64.Trace) :=
  (Quic.InstallKeys.ARM64.Entry (installPC base) s ∧ Quic.InstallKeys.ARM64.Grants os (installPC base) s) ∧
    Quic.InstallKeys.ARM64.RunTo os (installPC base) s t log

def Extract (os : OS) (base : Address) (s t : State) (log : Quic.HkdfExtract.ARM64.Trace) :=
  Quic.HkdfExtract.ARM64.Entry os (extractPC base) s ∧
    Quic.HkdfExtract.ARM64.RunTo os (extractPC base) s t log

def Expand (os : OS) (base : Address) (s t : State) (log : Quic.ExpandLabel.ARM64.Trace) :=
  Quic.ExpandLabel.ARM64.Entry os (expandPC base) s ∧
    Quic.ExpandLabel.ARM64.RunTo os (expandPC base) s t log

def Run (os : OS) (base delta : Address) (s : State) (log : Trace) : Prop :=
  ∃ i j a b c d e f g h k l out, Path base s log.initial i ∧ log.initial.length = 11 ∧
    Extract os base i j log.start ∧ Path base j log.prepare a ∧ log.prepare.length = 5 ∧
    Secret os base delta a b log.client ∧ Path base b log.middle c ∧ log.middle.length = 5 ∧
    Secret os base delta c d log.server ∧ Path base d log.setup e ∧ log.setup.length = 4 ∧
    Install os base e f log.keys ∧ Path base f log.last g ∧ log.last.length = 8 ∧
    Expand os base g h log.expand ∧ Path base h log.done k ∧ log.done.length = 4 ∧
    Extract os base k l log.master ∧ Path base l log.final out ∧ log.final.length = 7 ∧
    out.status = .Running ∧ out.pc = reg s 30 ∧ out.sp = s.sp ∧ reg out 0 = 0 ∧
    (∀ r : Fin 11, reg out (BitVec.ofNat 5 (19+r.val)) = reg s (BitVec.ofNat 5 (19+r.val))) ∧
    Post (bottom s) 1696 (pointers base s) (count s) s.mem.read8 out.mem.read8

def EqualAt (os : OS) (base delta : Address) :=
  ∀ s t, Entry base s ∧ Grants os base delta s → Entry base t ∧ Grants os base delta t →
    Public s t → ∃ log, Run os base delta s log ∧ Run os base delta t log

end Quic.HandshakeKeys.ARM64
