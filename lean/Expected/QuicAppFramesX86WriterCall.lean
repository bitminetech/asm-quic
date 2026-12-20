import Expected.QuicAppFramesWriter
import Expected.QuicAppFramesX86Platform
import Expected.QuicStreamOutX86Images

noncomputable section
namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline (Region)
open Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered (readsImage)
open Quic.HeapFree.Registered (inside)

variable {os : OS}

def writerGuest (a : Invocation os) (layout : WriterMap os.profile) (q : AppFrames.State)
    (job : Stream) (s : Cpu) : StreamOut.X86_64.Invocation os :=
  ⟨s,a.calls (writerSite os.profile),layout.calls,writer a.b a.calls layout q job,
    a.publicHeader,a.payloadLoan,a.readable,a.writable,a.executable⟩

/-- Permissions, code and translation facts for the writer and its callees.
    The live invocation, including all request values, is established by the caller. -/
structure WriterImage (a : Invocation os) (layout : WriterMap os.profile) (ring : Load os.profile) : Prop where
  text : WriterText a.b a.calls layout
  image : readsImage a.initial.mem.read (a.b.child .stream) StreamOut.Registered.x86Image
  executable : ∀ v, (writerText os.profile a.b).Contains v → a.executable v ∧ canonical v = true
  nested : ∀ q job s,
    (∀ v : Quic.Baseline.Address, untouched os.profile a.b v →
      (bytes s.mem) v.toNat = (bytes a.initial.mem) v.toNat) →
    StreamOut.X86_64.Loaded (a.calls (writerSite os.profile)) (writerGuest a layout q job s) →
    StreamOut.X86_64.Images (writerGuest a layout q job s) layout.lower ring

end Quic.AppFrames.X86_64
