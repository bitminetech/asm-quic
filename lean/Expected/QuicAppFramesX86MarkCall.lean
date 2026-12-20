import Expected.QuicAppFramesMark
import Expected.QuicAppFramesX86Platform
import Expected.QuicElicitX86Baseline

namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline (Region)
open Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)

structure MarkImage {os : OS} (a : Invocation os) : Prop where
  text : MarkText os.profile a.b
  executable : ∀ v, (markCode os.profile a.b).Contains v → a.executable v ∧ canonical v = true
  image : Elicit.X86_64.memoryImage (a.b.child .mark) a.initial.mem = Elicit.X86_64.byteImage

def MarkLoaded : (os : OS) → Load os.profile → Cpu → Prop
  | .linux,d,s => Nonempty (Elicit.X86_64.LoadedEntry .linux d s)
  | .windows,d,s => Nonempty (Elicit.X86_64.LoadedEntry .windows d s)
  | .macos,d,s => Nonempty (Elicit.X86_64.LoadedEntry .macos d s)

def markRun (b : Buffers) (s t : Cpu) :=
  Elicit.X86_64.runFetched (b.child .mark) s 3 = some t

def markChildren {os : OS} (a : Invocation os) (rest : Children Cpu) :=
  withMark rest (markRun a.b) fun s t es =>
    ∃ k : Control,
    MarkLoaded os (a.calls (markSite os.profile k)) s ∧ markRun a.b s t ∧
      es = Elicit.X86_64.modeledTrace s ∧
      Elicit.Registered.Footprint os.profile (markKey os.profile a.b a.calls k)

end Quic.AppFrames.X86_64
