import Expected.QuicOnClientHelloProtocol
import Expected.QuicOnClientHelloX86Decoder
import Expected.QuicAlpnLibp2pX86_64Baseline

namespace Quic.OnClientHello.X86_64
open X86
open Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load)
open Quic.AlpnLibp2p (Access Public reference)

def ProtocolEntry : (os : OS) → Load os.profile → Cpu → Prop
  | .linux => Quic.AlpnLibp2p.X86_64.Loaded .linux
  | .macos => Quic.AlpnLibp2p.X86_64.Loaded .macos
  | .windows => Quic.AlpnLibp2p.X86_64.Loaded .windows

def protocolKey : (os : OS) → Load os.profile → Cpu → Public
  | .linux => Quic.AlpnLibp2p.X86_64.key (os := .linux)
  | .macos => Quic.AlpnLibp2p.X86_64.key (os := .macos)
  | .windows => Quic.AlpnLibp2p.X86_64.key (os := .windows)

def protocolReturn {os : OS} (a : Invocation os) (s t : Cpu) : Prop :=
  let dest := s.mem.readSize .q s.regs.rsp
  ∃ es, Quic.AlpnLibp2p.X86_64.Executes (a.b.child .alpn) es s t ∧
    t.rip = dest ∧ ∀ e ∈ es, e.pc ≠ dest

def protocolWitness {os : OS} (a : Invocation os) (s t : Cpu) (es : List Access) : Prop :=
  let l := (a.calls (protocolSite os.profile))
  let key := protocolKey os l s
  ProtocolEntry os l s ∧
    es = Quic.AlpnLibp2p.X86_64.trace key ∧ es.length ≤ 32 + 16 * key.extent ∧
    Quic.AlpnLibp2p.X86_64.Executes l.actualEntry es s t ∧
    t.rip = AlpnLibp2p.callReturn l ∧ (∀ e ∈ es, e.pc ≠ AlpnLibp2p.callReturn l) ∧
    Quic.AlpnLibp2p.X86_64.Frame s t ∧ t.regs.rax = 0 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    t.mem = s.mem.writeSize .q key.output (reference key.bytes).2

def protocolChildren {os : OS} (a : Invocation os) (rest : Children Cpu) :=
  withProtocol rest (protocolReturn a) (protocolWitness a)

end Quic.OnClientHello.X86_64
