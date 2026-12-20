import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64ReaderRun

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {fit : representable a.b.q} {t : Arm64.State} {es : ReaderLog}

theorem AtReader.invoke (h : AtReader a fit s) (e : Loaded l a) (z : ReaderImage a)
    (ring : Load os.profile) (rest : Children Arm64.State) (reach : reachesReader a.b.q fit) :
    ∃ t es, Route engine os.profile a.b
        (gateChildren a ring (varintChildren a (lengthChildren a (readerChildren a rest))))
        [.nested .payload (.inr (.inr (.inr (.inl es))))] s t ∧ ReadBack a fit s t es := by
  have grant := h.granted e z reach
  obtain ⟨u,log,run,post⟩ := h.execute e grant reach
  refine ⟨u,log,.call .payload (Call.reader.present _) (congrArg some h.pc)
    ⟨log,run⟩ ⟨grant,run,post.cert⟩ ?_,post⟩
  rintro other ⟨fs,alt⟩
  have same := StreamRead.ARM64.Steps.deterministic run alt
  exact same.2

theorem ReadBack.same {a' : Invocation os} {s' t' : Arm64.State} {fs : ReaderLog}
    {fit' : representable a'.b.q}
    (left : ReadBack a fit s t es) (right : ReadBack a' fit' s' t' fs)
    (buffers : a.b = a'.b)
    (agree : HeaderAgreement a.b (bytes a.initial.mem) (bytes a'.initial.mem) a.publicHeader) :
    es = fs := by
  have same (b c : Buffers) (eq : b = c) (f : representable b.q) (f' : representable c.q)
      (m u : Bytes) (pub pub' : Nat → Prop)
      (x : ReaderReport (readerModel os) b f m pub es)
      (y : ReaderReport (readerModel os) c f' u pub' fs)
      (sameHeaders : HeaderAgreement b m u pub) : es = fs := by
    subst c
    exact ReaderReport.same (readerVerified os) x y sameHeaders
  exact same _ _ buffers _ _ _ _ _ _ left.report right.report agree

end Quic.StreamFrame.ARM64
