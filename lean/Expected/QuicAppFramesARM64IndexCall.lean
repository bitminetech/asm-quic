import Expected.QuicAppFramesIndexCall
import Expected.QuicAppFramesARM64Platform
import Expected.QuicStreamAtARM64

namespace Quic.AppFrames.ARM64
open Arm64
open Quic.Baseline (Region)
open Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)

structure IndexImage {os : OS} (a : Invocation os) : Prop where
  text : IndexRegion os.profile a.b
  image : StreamAt.ARM64.HasImage (a.b.child .index) a.initial.mem

def IndexLoaded : (os : OS) → Load os.profile → Arm64.State → Prop
  | .linux,d,s => StreamAt.ARM64.Entry .linux d s
  | .macos,d,s => StreamAt.ARM64.Entry .macos d s
  | .windows,d,s => StreamAt.ARM64.Entry .windows d s

def indexRun (b : Buffers) (s t : Arm64.State) :=
  ∃ es : IndexLog, es.length = 8 ∧ Rd8.ARM64.Fetched (StreamAt.ARM64.program (b.child .index)) s es t

def indexChildren {os : OS} (a : Invocation os) (rest : Children Arm64.State) :=
  withIndex rest (indexRun a.b) fun s t es =>
    IndexLoaded os (a.calls (indexSite os.profile)) s ∧ es.length = 8 ∧
      Rd8.ARM64.Fetched (StreamAt.ARM64.program (a.b.child .index)) s es t ∧
      StreamAt.Registered.Footprint os.profile (indexKey os.profile a.b a.calls)

end Quic.AppFrames.ARM64
