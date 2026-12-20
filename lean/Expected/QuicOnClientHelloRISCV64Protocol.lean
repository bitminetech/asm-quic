import Expected.QuicOnClientHelloProtocol
import Expected.QuicOnClientHelloRISCV64Decoder
import Expected.QuicAlpnLibp2pRISCV64Baseline

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load)
open Quic.AlpnLibp2p (Access Public reference)

/-- During this leaf only the result word may change. In particular, protect
    the staged count and ALPN bytes, which are mutable in the caller. -/
def protocolFootprint (a : Invocation) (i : Nat) : Prop :=
  ∀ j < 8, i ≠ (a.physical (a.b.fp .linuxRV + 120) + BitVec.ofNat 64 j).toNat

def protocolState (a : Invocation) (s : RAMMachine) : Quic.AlpnLibp2p.RISCV64.State :=
  ⟨s,a.physical,a.executable,a.readable,protocolFootprint a⟩

def protocolReturn (a : Invocation) (s t : RAMMachine) : Prop :=
  ∃ dest, s.regs.get? .x1 = some dest ∧
    ∃ es u, Quic.AlpnLibp2p.RISCV64.Steps (a.b.child .alpn) dest (protocolState a s) es u ∧ u.cpu = t

def protocolWitness (a : Invocation) (s t : RAMMachine) (es : List Access) : Prop :=
  let l := (a.calls (protocolSite .linuxRV))
  let key := Quic.AlpnLibp2p.RISCV64.key l (protocolState a s)
  Quic.AlpnLibp2p.RISCV64.Loaded l (protocolState a s) ∧
    es = Quic.AlpnLibp2p.RISCV64.trace key ∧ es.length ≤ 32 + 16 * key.extent ∧
    Quic.AlpnLibp2p.RISCV64.Steps l.actualEntry (AlpnLibp2p.callReturn l) (protocolState a s) es (protocolState a t) ∧
    Quic.AlpnLibp2p.RISCV64.Frame (protocolState a s) (protocolState a t) ∧
    Quic.AlpnLibp2p.RISCV64.reg t .x10 = 0 ∧
    t.mem = (patchWord s (a.physical key.output) (reference key.bytes).2).mem

def protocolChildren (a : Invocation) (rest : Children RAMMachine) :=
  withProtocol rest (protocolReturn a) (protocolWitness a)

end Quic.OnClientHello.RISCV64
