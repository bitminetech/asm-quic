import Expected.QuicOnClientHelloX86OctetDecoder
import Expected.QuicOnClientHelloX86SignatureImage
import Expected.QuicOnClientHelloReader
import Expected.QuicOnClientHelloX86ProtocolImage
import Expected.QuicTPReadX86Machine

noncomputable section
namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline (Region Address)
open Quic.HeapFree.Registered (inside)
open Quic.OnClientHello.Registered

variable {os : OS}

def readerAt (a : Invocation os) (r : ReaderPlan os.profile) (s : Cpu) (lo hi : Address) :
    TPRead.X86_64.Invocation os :=
  ⟨s,(a.calls (readerSite os.profile)),r.calls,r.buffers a.b lo hi,a.readable,a.writable,a.executable⟩

def liveReader (a : Invocation os) (r : ReaderPlan os.profile) (s : Cpu) :=
  readerAt a r s s.regs.rdi s.regs.rsi

def readerChildren (a : Invocation os) (r : ReaderPlan os.profile) :=
  withReader (fun s t =>
    let z := liveReader a r s
    TPRead.Registered.First TPRead.X86_64.engine os.profile z.b (TPRead.X86_64.children z) s t)
    (fun s t log =>
      let z := liveReader a r s
      TPRead.X86_64.Admitted (a.calls (readerSite os.profile)) z ∧
        TPRead.Registered.Route TPRead.X86_64.engine os.profile z.b (TPRead.X86_64.children z) log s t)

def children (a : Invocation os) (r : ReaderPlan os.profile) :=
  decodedChildren a (Octet.decodedChildren a (protocolChildren a (signatureChildren a (readerChildren a r))))

structure ReaderResources (a : Invocation os) (r : ReaderPlan os.profile)
    (s : Cpu) (lo hi : Address) : Prop where
  incoming : TPRead.Registered.callerBinding (a.calls (readerSite os.profile)) (r.buffers a.b lo hi)
    s.mem.read
    (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i))
  text : ∀ m : Mem, TPRead.Registered.Immutable os.profile (r.buffers a.b lo hi) m.read s.mem.read →
    TPRead.X86_64.Text (readerAt a r s lo hi) m
  decoder : TPRead.X86_64.DecoderImage (readerAt a r s lo hi)
  comparison : TPRead.X86_64.Comparison (readerAt a r s lo hi)
  token : TPRead.X86_64.TokenImage (readerAt a r s lo hi)

structure ReaderImage (a : Invocation os) (r : ReaderPlan os.profile) : Prop where
  layout : ReaderMap a.calls r a.b
  executable : ∀ v, (readerCode os.profile a.b).Contains v → a.executable v ∧ canonical v = true
  resources : ∀ s, ImageFrame a s → ∀ lo hi : Address, lo.toNat ≤ hi.toNat →
    inside a.b.input lo (hi.toNat - lo.toNat) → ReaderResources a r s lo hi

end Quic.OnClientHello.X86_64
