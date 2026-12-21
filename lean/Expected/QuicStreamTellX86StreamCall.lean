import Expected.QuicStreamTellStreamCall
import Expected.QuicStreamTellX86Platform
import Expected.QuicStreamHandleX86Call

namespace Quic.StreamTell.X86_64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.Handle.Registered (TraceEvent)
open X86

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def handleOS : OS → Handle.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def handleLoad {os : OS} (l : Load os.profile) : Load (handleOS os).profile := by
  cases os <;> exact l

def streamRaw {os : OS} (base : Address) (inner : Load os.profile) (s t : Cpu) : Prop :=
  ∃ head middle tail : StreamLog, ∃ first last : Cpu,
    head.length = 9 ∧ tail.length = 2 ∧
    StreamHandle.X86_64.Fetched base s head first ∧
    (Handle.X86_64.registered (handleOS os)).fetched (handleLoad inner) first middle last ∧
    StreamHandle.X86_64.Fetched base last tail t

structure StreamRun {os : OS} (a : Invocation os) (inner : Load os.profile) (i : Fin 5)
    (out : Quic.Baseline.Address) (s t : Cpu) (es : StreamLog) : Prop where
  entry : Nonempty (StreamHandle.X86_64.Entry (handleOS os) (handleLoad (a.calls (streamSite os.profile i))) (handleLoad inner) s)
  ran : StreamHandle.X86_64.Invocation (handleOS os) (handleLoad (a.calls (streamSite os.profile i))) (handleLoad inner) s es t
  args : s.regs.rdi = a.b.arena ∧ s.regs.rsi = a.b.stream ∧ s.regs.rdx = out ∧
    s.regs.rsp = childSP os.profile a.b

def streamChildren {os : OS} (a : Invocation os) (inner : Load os.profile) (rest : Children Cpu) :=
  withStreamHandle rest (streamRaw (a.b.child .streamHandle) inner)
    (fun s t es => ∃ i out, StreamRun a inner i out s t es)

end Quic.StreamTell.X86_64
