import Expected.QuicStreamTellStreamCall
import Expected.QuicStreamTellARM64Platform
import Expected.QuicStreamHandleARM64Call

namespace Quic.StreamTell.ARM64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.Handle.Registered (TraceEvent)
open Arm64

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def handleOS : OS → Handle.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def handleLoad {os : OS} (l : Load os.profile) : Load (handleOS os).profile := by
  cases os <;> exact l

def streamRaw {os : OS} (base : Address) (inner : Load os.profile) (s t : Arm64.State) : Prop :=
  ∃ head middle tail : StreamLog, ∃ first last : Arm64.State,
    head.length = 11 ∧ tail.length = 2 ∧
    StreamHandle.ARM64.Fetched (StreamHandle.ARM64.program base) s head first ∧
    (Handle.ARM64.registered (handleOS os)).fetched (handleLoad inner) first middle last ∧
    StreamHandle.ARM64.Fetched (StreamHandle.ARM64.program base) last tail t

structure StreamRun {os : OS} (a : Invocation os) (inner : Load os.profile) (i : Fin 5)
    (out : Quic.Baseline.Address) (s t : Arm64.State) (es : StreamLog) : Prop where
  entry : Nonempty (StreamHandle.ARM64.Entry (handleOS os) (handleLoad (a.calls (streamSite os.profile i))) (handleLoad inner) s)
  ran : StreamHandle.ARM64.Invocation (handleOS os) (handleLoad (a.calls (streamSite os.profile i))) (handleLoad inner) s es t
  args : StreamHandle.ARM64.argument s 0 = a.b.arena ∧ StreamHandle.ARM64.argument s 1 = a.b.stream ∧
    StreamHandle.ARM64.argument s 2 = out ∧ s.sp = childSP os.profile a.b

def streamChildren {os : OS} (a : Invocation os) (inner : Load os.profile) (rest : Children Arm64.State) :=
  withStreamHandle rest (streamRaw (a.b.child .streamHandle) inner)
    (fun s t es => ∃ i out, StreamRun a inner i out s t es)

end Quic.StreamTell.ARM64
