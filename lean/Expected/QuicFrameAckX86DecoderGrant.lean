import Expected.QuicFrameAckDecoderResult
import Expected.QuicFrameAckX86Setup

namespace Quic.FrameAck.X86_64

open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.TPRead.Registered (readsImage)
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {os : OS} {a : Invocation os}

structure DecoderLease (a : Invocation os) : Prop where
  code : TripleCode os.profile a.b
  text : readsImage a.initial.mem.read (a.b.child .triple) (V3.Linked.text os.profile)
  exec : ∀ v, (tripleCode os.profile a.b).Contains v → a.executable v ∧ canonical v = true

def decoderOS : OS → V3.X86_64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

theorem decoderOS_eq (os : OS) : os.profile = (decoderOS os).profile := by cases os <;> rfl

end Quic.FrameAck.X86_64
