import Expected.QuicOnClientHelloProtocol
import Expected.QuicOnClientHelloARM64Decoder
import Expected.QuicAlpnLibp2pARM64Baseline

namespace Quic.OnClientHello.ARM64
open Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load)
open Quic.AlpnLibp2p (Access Public reference)

def ProtocolEntry : (os : OS) → Load os.profile → Arm64.State → Prop
  | .linux => Quic.AlpnLibp2p.ARM64.Loaded .linux
  | .macos => Quic.AlpnLibp2p.ARM64.Loaded .macos
  | .windows => Quic.AlpnLibp2p.ARM64.Loaded .windows

def protocolKey : (os : OS) → Load os.profile → Arm64.State → Public
  | .linux => Quic.AlpnLibp2p.ARM64.key (os := .linux)
  | .macos => Quic.AlpnLibp2p.ARM64.key (os := .macos)
  | .windows => Quic.AlpnLibp2p.ARM64.key (os := .windows)

def protocolReturn {os : OS} (a : Invocation os) (s t : Arm64.State) : Prop :=
  let dest := s.readReg64 .lr
  ∃ es, Quic.AlpnLibp2p.ARM64.Executes (a.b.child .alpn) es s t ∧
    t.pc = dest ∧ ∀ e ∈ es, e.pc ≠ dest

def protocolWitness {os : OS} (a : Invocation os) (s t : Arm64.State) (es : List Access) : Prop :=
  let l := (a.calls (protocolSite os.profile))
  let key := protocolKey os l s
  ProtocolEntry os l s ∧
    es = Quic.AlpnLibp2p.ARM64.trace key ∧ es.length ≤ 32 + 16 * key.extent ∧
    Quic.AlpnLibp2p.ARM64.Executes l.actualEntry es s t ∧
    t.pc = AlpnLibp2p.callReturn l ∧ (∀ e ∈ es, e.pc ≠ AlpnLibp2p.callReturn l) ∧
    Quic.AlpnLibp2p.ARM64.Frame s t ∧ Quic.AlpnLibp2p.ARM64.span t = 0 ∧ t.status = .Running ∧
    t.mem = s.mem.write64 key.output (reference key.bytes).2

def protocolChildren {os : OS} (a : Invocation os) (rest : Children Arm64.State) :=
  withProtocol rest (protocolReturn a) (protocolWitness a)

end Quic.OnClientHello.ARM64
