import Expected.QuicStreamReadX86_64
import Expected.QuicStreamFrameReaderCall
import Expected.QuicStreamFrameX86Platform

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamFrame.Registered

structure ReaderImage {os : OS} (a : Invocation os) : Prop where
  text : ReaderText os.profile a.b
  executable : ∀ v, (readerCode os.profile a.b).Contains v → a.executable v ∧ canonical v = true
  image : ∀ i < StreamRead.X86_64.image.length,
    a.initial.mem.read (StreamRead.address (a.b.child .payload) i) =
      StreamRead.X86_64.image[i]!.toBitVec

def readerState {os : OS} (a : Invocation os) (s : Cpu) : StreamRead.X86_64.State :=
  ⟨s,a.b.q.arena,a.b.q.start+a.b.q.room,
    visibleHeader a.b a.publicHeader,a.payloadLoan,a.readable,a.writable,a.executable,[]⟩

def ReaderLoaded : (os : OS) → Load os.profile → StreamRead.X86_64.State → Prop
  | .linux => StreamRead.X86_64.Loaded .linux
  | .macos => StreamRead.X86_64.Loaded .macos
  | .windows => StreamRead.X86_64.Loaded .windows

def readerRun {os : OS} (a : Invocation os) (s t : Cpu) (es : ReaderLog) :=
  let d := a.calls (readerSite os.profile)
  StreamRead.X86_64.Steps d.actualEntry (StreamRead.continuation d) (readerState a s) es (readerState a t)

def readerChildren {os : OS} (a : Invocation os) (rest : Children Cpu) :=
  withReader rest (readerRun a) fun s t es =>
    ReaderLoaded os (a.calls (readerSite os.profile)) (readerState a s) ∧
    readerRun a s t es ∧ readerCert os.profile a.b es

end Quic.StreamFrame.X86_64
