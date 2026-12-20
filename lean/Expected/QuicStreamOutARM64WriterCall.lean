import Expected.QuicStreamOutWriter
import Expected.QuicStreamOutARM64Platform
import Expected.QuicStreamFrameARM64Images

noncomputable section
namespace Quic.StreamOut.ARM64
open Arm64
open Quic.Baseline (Region)
open Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered (readsImage)
open Quic.HeapFree.Registered (inside)

variable {os : OS}

def writerGuest (a : Invocation os) (layout : WriterMap os.profile) (q : StreamOut.State)
    (job : Transfer) (s : Arm64.State) : StreamFrame.ARM64.Invocation os :=
  ⟨s,a.calls (writerSite os.profile),layout.calls,writer a.b a.calls layout q job,
    a.publicHeader,a.payloadLoan⟩

/-- Permissions, code and translation facts for the writer and its callees.
    The live invocation, including all request values, is established by the caller. -/
structure WriterImage (a : Invocation os) (layout : WriterMap os.profile) (ring : Load os.profile) : Prop where
  text : WriterText a.b a.calls layout
  image : ∀ m : Memory,
    (∀ v, (writerText os.profile a.b).Contains v → m.read8 v = a.initial.mem.read8 v) →
    (∀ v, m.perm v = a.initial.mem.perm v) →
    StreamFrame.ARM64.HasImage (a.b.child .frame) m ∧
      readsImage m.read8 (a.b.child .frame) (StreamFrame.Registered.fetchImage os.profile)
  executable : ∀ v n, inside (writerText os.profile a.b) v n → a.initial.mem.canExec v n = true
  nested : ∀ q job s,
    (∀ v : Quic.Baseline.Address, untouched os.profile a.b v →
      (bytes s.mem) v.toNat = (bytes a.initial.mem) v.toNat) →
    StreamFrame.ARM64.Loaded (a.calls (writerSite os.profile)) (writerGuest a layout q job s) →
    StreamFrame.ARM64.Images (writerGuest a layout q job s) ring

end Quic.StreamOut.ARM64
