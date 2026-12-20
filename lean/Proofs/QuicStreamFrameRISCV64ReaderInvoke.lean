import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64ReaderRun

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {fit : representable a.b.q} {t : RAMMachine} {es : ReaderLog}

theorem AtReader.invoke (h : AtReader a fit s) (e : Loaded l a) (z : ReaderImage a)
    (put : PutImage a) (ring : Load .linuxRV) (rest : Children RAMMachine) (reach : reachesReader a.b.q fit) :
    ∃ t es, Route engine .linuxRV a.b
        (gateChildren a ring (varintChildren a put (lengthChildren a (readerChildren a rest))))
        [.nested .payload (.inr (.inr (.inr (.inl es))))] s t ∧ ReadBack a fit s t es := by
  have grant := h.granted e z reach
  obtain ⟨u,log,run,post⟩ := h.execute e grant reach
  refine ⟨u,log,.call .payload (Call.reader.present _) h.pc
    ⟨log,run⟩ ⟨grant,run,post.cert⟩ ?_,post⟩
  rintro other ⟨fs,alt⟩
  have same := StreamRead.RISCV64.Steps.deterministic run alt
  exact same.2

theorem ReadBack.same {a' : Invocation} {s' t' : RAMMachine} {fs : ReaderLog}
    {fit' : representable a'.b.q}
    (left : ReadBack a fit s t es) (right : ReadBack a' fit' s' t' fs)
    (buffers : a.b = a'.b)
    (agree : HeaderAgreement a.b (bytes a a.initial) (bytes a' a'.initial) a.publicHeader) :
    es = fs := by
  have same (b c : Buffers) (eq : b = c) (f : representable b.q) (f' : representable c.q)
      (m u : Bytes) (pub pub' : Nat → Prop)
      (x : ReaderReport readerModel b f m pub es)
      (y : ReaderReport readerModel c f' u pub' fs)
      (sameHeaders : HeaderAgreement b m u pub) : es = fs := by
    subst c
    exact ReaderReport.same (readerVerified) x y sameHeaders
  exact same _ _ buffers _ _ _ _ _ _ left.report right.report agree

end Quic.StreamFrame.RISCV64
