import Expected.QuicAppFramesWriter
import Expected.QuicAppFramesARM64Platform
import Expected.QuicStreamOutARM64Images

noncomputable section
namespace Quic.AppFrames.ARM64
open Arm64
open Quic.Baseline (Region)
open Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered (readsImage)
open Quic.HeapFree.Registered (inside)

variable {os : OS}

def writerGuest (a : Invocation os) (layout : WriterMap os.profile) (q : AppFrames.State)
    (job : Stream) (s : Arm64.State) : StreamOut.ARM64.Invocation os :=
  ⟨s,a.calls (writerSite os.profile),layout.calls,writer a.b a.calls layout q job,
    a.publicHeader,a.payloadLoan⟩

/-- Permissions, code and translation facts for the writer and its callees.
    The live invocation, including all request values, is established by the caller. -/
structure WriterImage (a : Invocation os) (layout : WriterMap os.profile) (ring : Load os.profile) : Prop where
  text : WriterText a.b a.calls layout
  image : ∀ m : Memory,
    (∀ v, (writerText os.profile a.b).Contains v → m.read8 v = a.initial.mem.read8 v) →
    (∀ v, m.perm v = a.initial.mem.perm v) →
    StreamOut.ARM64.HasImage (a.b.child .stream) m ∧
      readsImage m.read8 (a.b.child .stream) (StreamOut.Registered.fetchImage os.profile)
  executable : ∀ v n, inside (writerText os.profile a.b) v n → a.initial.mem.canExec v n = true
  nested : ∀ q job s,
    (∀ v : Quic.Baseline.Address, untouched os.profile a.b v →
      (bytes s.mem) v.toNat = (bytes a.initial.mem) v.toNat) →
    StreamOut.ARM64.Loaded (a.calls (writerSite os.profile)) (writerGuest a layout q job s) →
    StreamOut.ARM64.Images (writerGuest a layout q job s) layout.lower ring

end Quic.AppFrames.ARM64
