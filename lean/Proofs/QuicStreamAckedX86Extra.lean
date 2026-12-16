import Expected.QuicStreamAckedX86Insert
import Proofs.QuicStreamLostX86_64Equal
import Proofs.QuicStreamAckedX86CallSafe
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.CrxTouches.Registered (Obs)
open Quic.RangesAdd.Registered (Entered Runs requirements)

theorem insertEqual (os : OS) : Equal (requirements (insertModel os)) := by
  cases os with
  | linux => exact RangesAdd.X86_64.linux_equal
  | windows => exact RangesAdd.X86_64.windows_equal
  | macos => exact RangesAdd.X86_64.macos_equal

theorem insertKept {es : List Obs} (h : InsertRun (insertModel os) l s es t) :
    Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s :=
  StreamLoss.X86_64.kept (base := l.actualEntry) (cont := l.actualCall + 5) (es := es) h.run

end Quic.StreamAcked.X86_64
