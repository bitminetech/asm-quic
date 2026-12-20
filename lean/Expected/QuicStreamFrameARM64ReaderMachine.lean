import Expected.QuicStreamReadARM64
import Expected.QuicStreamFrameReaderCall
import Expected.QuicStreamFrameARM64Platform

namespace Quic.StreamFrame.ARM64
open Arm64
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamFrame.Registered

structure ReaderImage {os : OS} (a : Invocation os) : Prop where
  text : ReaderText os.profile a.b
  aligned : a.b.entry.toNat % 4 = 0
  image : ∀ m : Memory,
    (∀ v, (readerCode os.profile a.b).Contains v → m.read8 v = a.initial.mem.read8 v) →
    (∀ v, m.perm v = a.initial.mem.perm v) → StreamRead.ARM64.Image (a.b.child .payload) m

def readerState {os : OS} (a : Invocation os) (s : Arm64.State) : StreamRead.ARM64.State :=
  ⟨s,a.b.q.arena,a.b.q.start+a.b.q.room,
    visibleHeader a.b a.publicHeader,a.payloadLoan,[]⟩

def ReaderLoaded : (os : OS) → Load os.profile → StreamRead.ARM64.State → Prop
  | .linux => StreamRead.ARM64.Loaded .linux
  | .macos => StreamRead.ARM64.Loaded .macos
  | .windows => StreamRead.ARM64.Loaded .windows

def readerRun {os : OS} (a : Invocation os) (s t : Arm64.State) (es : ReaderLog) :=
  let d := a.calls (readerSite os.profile)
  StreamRead.ARM64.Steps d.actualEntry (StreamRead.continuation d) s es t

def readerChildren {os : OS} (a : Invocation os) (rest : Children Arm64.State) :=
  withReader rest (readerRun a) fun s t es =>
    ReaderLoaded os (a.calls (readerSite os.profile)) (readerState a s) ∧
    readerRun a s t es ∧ readerCert os.profile a.b es

end Quic.StreamFrame.ARM64
