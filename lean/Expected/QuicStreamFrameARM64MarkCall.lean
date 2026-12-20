import Expected.QuicStreamFrameMark
import Expected.QuicStreamFrameARM64Platform
import Expected.QuicElicitARM64Baseline

namespace Quic.StreamFrame.ARM64
open Arm64
open Quic.Baseline (Region)
open Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)

structure MarkImage {os : OS} (a : Invocation os) : Prop where
  text : MarkText os.profile a.b
  image : Elicit.ARM64.HasImage (a.b.child .mark) a.initial.mem

def MarkLoaded : (os : OS) → Load os.profile → Arm64.State → Prop
  | .linux,d,s => Elicit.ARM64.LoadedEntry .linux d s
  | .windows,d,s => Elicit.ARM64.LoadedEntry .windows d s
  | .macos,d,s => Elicit.ARM64.LoadedEntry .macos d s

def markRun (b : Buffers) (s t : Arm64.State) :=
  Elicit.ARM64.CountedSteps (Elicit.ARM64.program (b.child .mark)) 5 s t

def markChildren {os : OS} (a : Invocation os) :=
  withMark (markRun a.b) fun s t es =>
    MarkLoaded os (a.calls (markSite os.profile)) s ∧ markRun a.b s t ∧
      es = Elicit.ARM64.modeledTrace (a.b.child .mark) s ∧
      Elicit.Registered.Footprint os.profile (markKey os.profile a.b a.calls)

end Quic.StreamFrame.ARM64
