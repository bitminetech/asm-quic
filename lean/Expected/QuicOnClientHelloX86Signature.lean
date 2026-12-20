import Expected.QuicOnClientHelloSignature
import Expected.QuicOnClientHelloX86Decoder
import Expected.QuicSigalgsOkX86_64Baseline

namespace Quic.OnClientHello.X86_64
open X86
open Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load)
open Quic.SigalgsOk (Access Public reference)

def SignatureEntry : (os : OS) → Load os.profile → Cpu → Prop
  | .linux => Quic.SigalgsOk.X86_64.Loaded .linux
  | .macos => Quic.SigalgsOk.X86_64.Loaded .macos
  | .windows => Quic.SigalgsOk.X86_64.Loaded .windows

def signatureKey : (os : OS) → Load os.profile → Cpu → Public
  | .linux => Quic.SigalgsOk.X86_64.key (os := .linux)
  | .macos => Quic.SigalgsOk.X86_64.key (os := .macos)
  | .windows => Quic.SigalgsOk.X86_64.key (os := .windows)

def signatureReturn {os : OS} (a : Invocation os) (s t : Cpu) : Prop :=
  let dest := s.mem.readSize .q s.regs.rsp
  ∃ es, Quic.SigalgsOk.X86_64.Executes (a.b.child .signature) es s t ∧
    t.rip = dest ∧ ∀ e ∈ es, e.pc ≠ dest

def signatureWitness {os : OS} (a : Invocation os) (s t : Cpu) (es : List Access) : Prop :=
  let l := (a.calls (signatureSite os.profile))
  let key := signatureKey os l s
  SignatureEntry os l s ∧
    es = Quic.SigalgsOk.X86_64.trace key ∧ es.length ≤ 32 + 16 * key.extent ∧
    Quic.SigalgsOk.X86_64.Executes l.actualEntry es s t ∧
    t.rip = SigalgsOk.callReturn l ∧ (∀ e ∈ es, e.pc ≠ SigalgsOk.callReturn l) ∧
    Quic.SigalgsOk.X86_64.Frame s t ∧ t.regs.rax = 0 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    t.mem = s.mem.writeSize .q key.output (reference key.bytes).2

def signatureChildren {os : OS} (a : Invocation os) (rest : Children Cpu) :=
  withSignature rest (signatureReturn a) (signatureWitness a)

end Quic.OnClientHello.X86_64
