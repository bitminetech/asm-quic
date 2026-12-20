import Expected.QuicOnClientHelloSignature
import Expected.QuicOnClientHelloARM64Decoder
import Expected.QuicSigalgsOkARM64Baseline

namespace Quic.OnClientHello.ARM64
open Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load)
open Quic.SigalgsOk (Access Public reference)

def SignatureEntry : (os : OS) → Load os.profile → Arm64.State → Prop
  | .linux => Quic.SigalgsOk.ARM64.Loaded .linux
  | .macos => Quic.SigalgsOk.ARM64.Loaded .macos
  | .windows => Quic.SigalgsOk.ARM64.Loaded .windows

def signatureKey : (os : OS) → Load os.profile → Arm64.State → Public
  | .linux => Quic.SigalgsOk.ARM64.key (os := .linux)
  | .macos => Quic.SigalgsOk.ARM64.key (os := .macos)
  | .windows => Quic.SigalgsOk.ARM64.key (os := .windows)

def signatureReturn {os : OS} (a : Invocation os) (s t : Arm64.State) : Prop :=
  let dest := s.readReg64 .lr
  ∃ es, Quic.SigalgsOk.ARM64.Executes (a.b.child .signature) es s t ∧
    t.pc = dest ∧ ∀ e ∈ es, e.pc ≠ dest

def signatureWitness {os : OS} (a : Invocation os) (s t : Arm64.State) (es : List Access) : Prop :=
  let l := (a.calls (signatureSite os.profile))
  let key := signatureKey os l s
  SignatureEntry os l s ∧
    es = Quic.SigalgsOk.ARM64.trace key ∧ es.length ≤ 32 + 16 * key.extent ∧
    Quic.SigalgsOk.ARM64.Executes l.actualEntry es s t ∧
    t.pc = SigalgsOk.callReturn l ∧ (∀ e ∈ es, e.pc ≠ SigalgsOk.callReturn l) ∧
    Quic.SigalgsOk.ARM64.Frame s t ∧ Quic.SigalgsOk.ARM64.span t = 0 ∧ t.status = .Running ∧
    t.mem = s.mem.write64 key.output (reference key.bytes).2

def signatureChildren {os : OS} (a : Invocation os) (rest : Children Arm64.State) :=
  withSignature rest (signatureReturn a) (signatureWitness a)

end Quic.OnClientHello.ARM64
