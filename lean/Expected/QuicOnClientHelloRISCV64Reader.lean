import Expected.QuicOnClientHelloRISCV64OctetDecoder
import Expected.QuicOnClientHelloRISCV64SignatureImage
import Expected.QuicOnClientHelloReader
import Expected.QuicOnClientHelloRISCV64ProtocolImage
import Expected.QuicTPReadRISCV64Machine

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.Baseline (Region)
open Quic.HeapFree.Registered (inside)
open Quic.OnClientHello.Registered


def readerAt (a : Invocation) (r : ReaderPlan .linuxRV) (s : RAMMachine) (lo hi : Address) :
    TPRead.RISCV64.Invocation :=
  ⟨s,(a.calls (readerSite .linuxRV)),r.calls,r.buffers a.b lo hi,a.physical,a.executable,a.readable,a.footprint⟩

def liveReader (a : Invocation) (r : ReaderPlan .linuxRV) (s : RAMMachine) :=
  readerAt a r s (reg s .x10) (reg s .x11)

def readerChildren (a : Invocation) (r : ReaderPlan .linuxRV) :=
  withReader (fun s t =>
    let z := liveReader a r s
    TPRead.Registered.First TPRead.RISCV64.engine .linuxRV z.b (TPRead.RISCV64.children z) s t)
    (fun s t log =>
      let z := liveReader a r s
      TPRead.RISCV64.Admitted (a.calls (readerSite .linuxRV)) z ∧
        TPRead.Registered.Route TPRead.RISCV64.engine .linuxRV z.b (TPRead.RISCV64.children z) log s t)

def children (a : Invocation) (r : ReaderPlan .linuxRV) :=
  decodedChildren a (Octet.decodedChildren a (protocolChildren a (signatureChildren a (readerChildren a r))))

structure ReaderResources (a : Invocation) (r : ReaderPlan .linuxRV)
    (s : RAMMachine) (lo hi : Address) : Prop where
  incoming : TPRead.Registered.callerBinding (a.calls (readerSite .linuxRV)) (r.buffers a.b lo hi)
    (mappedRead a.physical s)
    (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i))
  wrapper : TPRead.Registered.readsImage (mappedRead a.physical s) (a.b.child .params)
    (TPRead.Registered.fetchImage .linuxRV)
  decoder : TPRead.RISCV64.DecoderImage (readerAt a r s lo hi)
  comparison : TPRead.RISCV64.Comparison (readerAt a r s lo hi)
  token : TPRead.RISCV64.TokenImage (readerAt a r s lo hi)

structure ReaderImage (a : Invocation) (r : ReaderPlan .linuxRV) : Prop where
  layout : ReaderMap a.calls r a.b
  executable : ∀ v, (readerCode .linuxRV a.b).Contains v → a.executable v
  protectedCode : ∀ v, (readerCode .linuxRV a.b).Contains v → a.footprint (a.physical v).toNat
  fetch : ∀ s, PlatformFrame a s → ∀ off ∈ TPRead.Registered.rvSites,
    InitialFetchGranules (mapping a s) s (a.b.child .params + BitVec.ofNat 64 off)
      (TPRead.RISCV64.halfword off) (TPRead.RISCV64.halfword (off + 2))
  resources : ∀ s, PlatformFrame a s → ∀ lo hi : Address, lo.toNat ≤ hi.toNat →
    inside a.b.input lo (hi.toNat - lo.toNat) → ReaderResources a r s lo hi

end Quic.OnClientHello.RISCV64
