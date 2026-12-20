import Expected.QuicOnClientHelloARM64OctetDecoder
import Expected.QuicOnClientHelloARM64SignatureImage
import Expected.QuicOnClientHelloReader
import Expected.QuicOnClientHelloARM64ProtocolImage
import Expected.QuicTPReadARM64Machine

noncomputable section
namespace Quic.OnClientHello.ARM64
open Arm64
open Quic.Baseline (Region Address)
open Quic.HeapFree.Registered (inside)
open Quic.OnClientHello.Registered

variable {os : OS}

def readerAt (a : Invocation os) (r : ReaderPlan os.profile) (s : Arm64.State) (lo hi : Address) :
    TPRead.ARM64.Invocation os :=
  ⟨s,(a.calls (readerSite os.profile)),r.calls,r.buffers a.b lo hi⟩

def liveReader (a : Invocation os) (r : ReaderPlan os.profile) (s : Arm64.State) :=
  readerAt a r s (reg s 0) (reg s 1)

def readerChildren (a : Invocation os) (r : ReaderPlan os.profile) :=
  withReader (fun s t =>
    let z := liveReader a r s
    TPRead.Registered.First TPRead.ARM64.engine os.profile z.b (TPRead.ARM64.children z) s t)
    (fun s t log =>
      let z := liveReader a r s
      TPRead.ARM64.Admitted (a.calls (readerSite os.profile)) z ∧
        TPRead.Registered.Route TPRead.ARM64.engine os.profile z.b (TPRead.ARM64.children z) log s t)

def children (a : Invocation os) (r : ReaderPlan os.profile) :=
  decodedChildren a (Octet.decodedChildren a (protocolChildren a (signatureChildren a (readerChildren a r))))

structure ReaderResources (a : Invocation os) (r : ReaderPlan os.profile)
    (s : Arm64.State) (lo hi : Address) : Prop where
  incoming : TPRead.Registered.callerBinding (a.calls (readerSite os.profile)) (r.buffers a.b lo hi)
    s.mem.read8
    (fun v n => s.mem.canExec v n = true)
  text : ∀ m : Memory, TPRead.Registered.Immutable os.profile (r.buffers a.b lo hi) m.read8 s.mem.read8 →
    (∀ v, m.perm v = s.mem.perm v) → TPRead.ARM64.Text (readerAt a r s lo hi) m
  decoder : TPRead.ARM64.DecoderImage (readerAt a r s lo hi)
  comparison : TPRead.ARM64.Comparison (readerAt a r s lo hi)

structure ReaderImage (a : Invocation os) (r : ReaderPlan os.profile) : Prop where
  layout : ReaderMap a.calls r a.b
  executable : ∀ v n, inside (readerCode os.profile a.b) v n → a.initial.mem.canExec v n = true
  resources : ∀ s, ImageFrame a s → ∀ lo hi : Address, lo.toNat ≤ hi.toNat →
    inside a.b.input lo (hi.toNat - lo.toNat) → ReaderResources a r s lo hi

end Quic.OnClientHello.ARM64
