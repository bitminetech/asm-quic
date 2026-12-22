import Proofs.QuicTlsHashX86_64Registered
import Proofs.AsmCrypto.X86_64.PlatformFrame

namespace Quic.MessageHash.X86_64
open X86
open Quic.TlsHash.X86_64
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

private theorem decodedDirection (data : List UInt8) (i : Instr) (s : Cpu)
    (live : s.ms = none) (f : Quic.TlsHash.X86_64.decode data = some i) :
    (step i s).flags.df = s.flags.df := by
  unfold Quic.TlsHash.X86_64.decode at f
  split at f <;> cases f
  all_goals
    change (if s.stopped then s else _ : Cpu).flags.df = _
    simp only [Cpu.stopped,live,Option.isSome_none,Bool.false_eq_true,if_false,Op.lockIllegal]
    repeat first | rfl | split | simp [Cpu.halt,live]

theorem wrapperDirection {link : LinkProfile} {base : Val} {s t : Cpu} {log : List Observation}
    (h : ObservedReplay link base s log t) : t.flags.df = s.flags.df := by
  induction h with
  | done => rfl
  | next live fetched _ ih =>
    exact ih.trans (decodedDirection _ _ _ live fetched)

theorem direction {link : LinkProfile} {base : Val} {s t : Cpu} {pre post : List Observation}
    {body : List Crypto.X86_64.Event} (h : Native.Run link base s t pre body post) :
    t.flags.df = s.flags.df := by
  obtain ⟨a,u,start,_,_,ret,_,finish,_⟩ := h
  obtain ⟨_,exec,_⟩ := Crypto.X86_64.returnAt_execution ret
  have sha : u.flags.df = a.flags.df := congrArg (fun p => p.2.2.2.2.2) exec.platform
  exact (wrapperDirection finish).trans (sha.trans (wrapperDirection start))

#print axioms direction
end Quic.MessageHash.X86_64
