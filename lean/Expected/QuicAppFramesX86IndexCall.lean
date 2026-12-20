import Expected.QuicAppFramesIndexCall
import Expected.QuicAppFramesX86Platform
import Expected.QuicStreamAtX86

namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline (Region)
open Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)

structure IndexImage {os : OS} (a : Invocation os) : Prop where
  text : IndexRegion os.profile a.b
  executable : ∀ v, (indexText os.profile a.b).Contains v → a.executable v ∧ canonical v = true
  image : StreamAt.X86_64.memoryImage (a.b.child .index) a.initial.mem = StreamAt.Registered.image os.profile

def IndexLoaded : (os : OS) → Load os.profile → Cpu → Prop
  | .linux,d,s => Nonempty (StreamAt.X86_64.Entry .linux d s)
  | .macos,d,s => Nonempty (StreamAt.X86_64.Entry .macos d s)
  | .windows,d,s => Nonempty (StreamAt.X86_64.Entry .windows d s)

def indexRun (b : Buffers) (s t : Cpu) :=
  ∃ es : IndexLog, es.length = 8 ∧ StreamAt.X86_64.Fetched (b.child .index) s es t

def indexChildren {os : OS} (a : Invocation os) (rest : Children Cpu) :=
  withIndex rest (indexRun a.b) fun s t es =>
    IndexLoaded os (a.calls (indexSite os.profile)) s ∧ es.length = 8 ∧
      StreamAt.X86_64.Fetched (a.b.child .index) s es t ∧
      StreamAt.Registered.Footprint os.profile (indexKey os.profile a.b a.calls)

end Quic.AppFrames.X86_64
