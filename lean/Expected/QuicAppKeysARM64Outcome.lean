import Expected.QuicAppKeysARM64Entry

namespace Quic.DeriveSecret.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.MessageHash (offset)
open Quic.HkdfExtract (within)

structure Environment (base delta : Address) (s : State) : Prop where
  codeEnd : base.toNat+112 ≤ 2^64
  code : HasImage base s.mem
  codeFree : ∀ i < 112, free s (offset base i) ∧ other s (offset base i)
  readStack : ∀ i < 12, s.mem.canRead (offset (stack s) (8*i)) 8 = true
  writeStack : ∀ i < 12, s.mem.canWrite (offset (stack s) (8*i)) 8 = true
  outFree : ∀ i < 112, ¬Quic.HkdfExtract.within (reg s 3) 32 (offset base i)
  hash : Native.Entry (hashPC base) delta (seed base s)
  hashFree : ∀ i < 68, free s (offset (hashPC base) i)
  shaFree : ∀ i < 896, free s (offset (Native.target (hashPC base) delta) i)

end Quic.DeriveSecret.ARM64

namespace Quic.InstallKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.MessageHash (offset)
open Quic.HkdfExtract (within)

structure Environment (base : Address) (s : State) : Prop where
  codeEnd : base.toNat+120 ≤ 2^64
  code : HasImage base s.mem
  codeFree : ∀ i < 120, clear s (offset base i)
  readStack : ∀ i < 12, s.mem.canRead (offset (stack s) (8*i)) 8 = true
  writeStack : ∀ i < 12, s.mem.canWrite (offset (stack s) (8*i)) 8 = true
  roleRead : s.mem.canRead (reg s 19+16) 8 = true
  flagsRead : s.mem.canRead (record (pointers base s)) 8 = true
  flagsWrite : s.mem.canWrite (record (pointers base s)) 8 = true

end Quic.InstallKeys.ARM64

namespace Quic.NextRxKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.MessageHash (offset)
open Quic.HkdfExtract (within)

structure Environment (base : Address) (s : State) : Prop where
  codeEnd : base.toNat+140 ≤ 2^64
  code : HasImage base s.mem
  codeFree : ∀ i < 140, clear s (offset base i)
  readStack : ∀ i < 12, s.mem.canRead (offset (stack s) (8*i)) 8 = true
  writeStack : ∀ i < 12, s.mem.canWrite (offset (stack s) (8*i)) 8 = true
  roleRead : s.mem.canRead (reg s 19+16) 8 = true
  hpRead : ∀ i < 2, s.mem.canRead (offset (reg s 19+1640) (8*i)) 8 = true
  hpWrite : ∀ i < 2, s.mem.canWrite (offset (reg s 19+1928) (8*i)) 8 = true

end Quic.NextRxKeys.ARM64

namespace Quic.AppKeys.ARM64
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
  next : ∀ t, Available s t →
    Quic.NextRxKeys.ARM64.pointers (nextPC base) t = updateArgs (pointers base s) →
    Quic.NextRxKeys.ARM64.Environment (nextPC base) t ∧ Quic.NextRxKeys.ARM64.Grants os (nextPC base) t

structure Trace where
  initial : List Event
  client : Quic.DeriveSecret.ARM64.Trace
  middle : List Event
  server : Quic.DeriveSecret.ARM64.Trace
  setup : List Event
  keys : Quic.InstallKeys.ARM64.Trace
  last : List Event
  next : Quic.NextRxKeys.ARM64.Trace
  final : List Event

def Secret (os : OS) (base delta : Address) (s t : State) (log : Quic.DeriveSecret.ARM64.Trace) :=
  (Quic.DeriveSecret.ARM64.Entry (secretPC base) delta s ∧ Quic.DeriveSecret.ARM64.Grants os (secretPC base) s) ∧
    Quic.DeriveSecret.ARM64.RunTo os (secretPC base) delta s t log

def Install (os : OS) (base : Address) (s t : State) (log : Quic.InstallKeys.ARM64.Trace) :=
  (Quic.InstallKeys.ARM64.Entry (installPC base) s ∧ Quic.InstallKeys.ARM64.Grants os (installPC base) s) ∧
    Quic.InstallKeys.ARM64.RunTo os (installPC base) s t log

def Next (os : OS) (base : Address) (s t : State) (log : Quic.NextRxKeys.ARM64.Trace) :=
  (Quic.NextRxKeys.ARM64.Entry (nextPC base) s ∧ Quic.NextRxKeys.ARM64.Grants os (nextPC base) s) ∧
    Quic.NextRxKeys.ARM64.RunTo os (nextPC base) s t log

def Run (os : OS) (base delta : Address) (s : State) (log : Trace) : Prop :=
  ∃ a b c d e f g h out, Path base s log.initial a ∧ log.initial.length = 12 ∧
    Secret os base delta a b log.client ∧ Path base b log.middle c ∧ log.middle.length = 5 ∧
    Secret os base delta c d log.server ∧ Path base d log.setup e ∧ log.setup.length = 4 ∧
    Install os base e f log.keys ∧ Path base f log.last g ∧ log.last.length = 1 ∧
    Next os base g h log.next ∧ Path base h log.final out ∧ log.final.length = 7 ∧
    out.status = .Running ∧ out.pc = reg s 30 ∧ out.sp = s.sp ∧ reg out 0 = reg s 19 + 1944 ∧
    (∀ r : Fin 11, reg out (BitVec.ofNat 5 (19+r.val)) = reg s (BitVec.ofNat 5 (19+r.val))) ∧
    Post (bottom s) 1776 (pointers base s) (count s) s.mem.read8 out.mem.read8

def EqualAt (os : OS) (base delta : Address) :=
  ∀ s t, Entry base s ∧ Grants os base delta s → Entry base t ∧ Grants os base delta t →
    Public s t → ∃ log, Run os base delta s log ∧ Run os base delta t log

end Quic.AppKeys.ARM64
