import Expected.QuicStreamAdvanceARM64Memory
import Expected.QuicInitialDeriveARM64Outcome
namespace Quic.InitialDerive.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HkdfExtract (atByte within)

open Quic.HeapFree.Registered (Event)


def RunTo (os : OS) (base : Address) (s out : State) (log : Trace) :=
  ∃ a b c, Start os base s log.front a ∧
    SideRun os base a b log.client ∧ SideRun os base b c log.server ∧
    Path (win os) base c log.restore out ∧ log.restore.length = 8 ∧
    out.status = .Running ∧ out.pc = reg s 30 ∧ out.sp = s.sp ∧ reg out 0 = reg s 0+96 ∧
    (∀ i : Fin 11, reg out (BitVec.ofNat 5 (19+i.val)) = reg s (BitVec.ofNat 5 (19+i.val))) ∧
    Quic.StreamAdvance.ARM64.MemoryFrame (fun _ => True) s.mem out.mem ∧
    Post (bottom s) 1904 (pointers base s) (count s) s.mem.read8 out.mem.read8

end Quic.InitialDerive.ARM64
