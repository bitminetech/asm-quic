import Expected.QuicDeriveSecretARM64Outcome
import Expected.QuicInstallKeysARM64Outcome
import Expected.QuicNextRxKeysARM64Outcome

namespace Quic.DeriveSecret.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset region)
open Quic.HkdfExtract (within atByte)
open Quic.ExpandLabel.ARM64 (OS)

def RunTo (os : OS) (base delta : Address) (s out : State) (log : Trace) : Prop :=
  ∃ a t u v, Path base s log.initial a ∧ log.initial.length = 13 ∧
    Native.Entry (hashPC base) delta a ∧ Native.countAt a = count s ∧
    Quic.MessageHash.ARM64.RunTo (hashPC base) delta a t log.beforeHash log.sha log.afterHash ∧
    Path base t log.setup u ∧ log.setup.length = 8 ∧
    Quic.ExpandLabel.ARM64.Entry os (expandPC base) u ∧
    Quic.ExpandLabel.ARM64.RunTo os (expandPC base) u v log.expand ∧
    Path base v log.final out ∧ log.final.length = 7 ∧
    out.status = .Running ∧ out.pc = reg s 30 ∧ out.sp = s.sp ∧ reg out 0 = reg s 3 + 32 ∧
    (∀ r : Fin 11, reg out (BitVec.ofNat 5 (19+r.val)) = reg s (BitVec.ofNat 5 (19+r.val))) ∧
    Post (bottom s) 1504 (pointers s) (count s) s.mem.read8 out.mem.read8

end Quic.DeriveSecret.ARM64

namespace Quic.InstallKeys.ARM64
open Arm64 Quic.Baseline
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset)
open Quic.ExpandLabel.ARM64 (OS)

def RunTo (os : OS) (base : Address) (s out : State) (log : Trace) : Prop :=
  ∃ a b c d, Path base s log.initial a ∧ log.initial.length = 17 ∧
    Call os base a b log.rx ∧ Path base b log.middle c ∧ log.middle.length = 3 ∧
    Call os base c d log.tx ∧ Path base d log.final out ∧ log.final.length = 10 ∧
    out.status = .Running ∧ out.pc = reg s 30 ∧ out.sp = s.sp ∧
    reg out 0 = record (pointers base s) + 368 ∧
    (∀ r : Fin 11, reg out (BitVec.ofNat 5 (19+r.val)) = reg s (BitVec.ofNat 5 (19+r.val))) ∧
    Post (bottom s) 1600 (pointers base s) s.mem.read8 out.mem.read8

end Quic.InstallKeys.ARM64

namespace Quic.NextRxKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset)
open Quic.HkdfExtract (within)
open Quic.ExpandLabel.ARM64 (OS)

def RunTo (os : OS) (base : Address) (s out : State) (log : Trace) : Prop :=
  ∃ a b c d, Path base s log.initial a ∧ log.initial.length = 20 ∧
    Update os base a b log.rx ∧ Path base b log.middle c ∧ log.middle.length = 3 ∧
    Call os base c d log.tx ∧ Path base d log.final out ∧ log.final.length = 12 ∧
    out.status = .Running ∧ out.pc = reg s 30 ∧ out.sp = s.sp ∧
    reg out 0 = reg s 19 + 1944 ∧
    (∀ r : Fin 11, reg out (BitVec.ofNat 5 (19+r.val)) = reg s (BitVec.ofNat 5 (19+r.val))) ∧
    Post (bottom s) 1680 (pointers base s) s.mem.read8 out.mem.read8

end Quic.NextRxKeys.ARM64
