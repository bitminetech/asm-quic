import Expected.QuicKeyUpdateX86Outcome

namespace Quic.KeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.ExpandLabel.X86_64 (OS)

def RunTo (os : OS) (base : Val) (s out : Cpu) (log : Trace) : Prop :=
  ∃ a b c d e f g h i j k l m n u v,
    Path base s log.initial a ∧ log.initial.length = 20 ∧
    Quic.Copy.X86_64.Executes (copyPC base) log.save a b ∧ log.save.length = 52 ∧
    Path base b log.promote c ∧ log.promote.length = 15 ∧
    Quic.Copy.X86_64.Executes (copyPC base) log.move c d ∧ log.move.length = 52 ∧
    Path base d log.start e ∧ log.start.length = 16 ∧
    Update os base e f log.client ∧ Path base f log.first g ∧ log.first.length = 12 ∧
    Quic.Copy.X86_64.Executes (copyPC base) log.copyClient g h ∧ log.copyClient.length = 36 ∧
    Path base h log.repeatStep i ∧ log.repeatStep.length = 18 ∧
    Update os base i j log.server ∧ Path base j log.second k ∧ log.second.length = 12 ∧
    Quic.Copy.X86_64.Executes (copyPC base) log.copyServer k l ∧ log.copyServer.length = 36 ∧
    Path base l log.setup m ∧ log.setup.length ≤ 16 ∧
    Call os base m n log.tx ∧ Path base n log.restore u ∧ log.restore.length = 5 ∧
    Next os base u v log.next ∧ Path base v log.final out ∧ log.final.length = 11 ∧
    out.ms = none ∧ out.rip = returnPC s ∧ out.regs.rsp = s.regs.rsp+8 ∧
    out.regs.rax = out.mem.readSize .q (s.regs.rbx+1640) ∧ nonvolatile out = nonvolatile s ∧
    Post (bottom s) 1856 (pointers base s) s.mem.read out.mem.read

end Quic.KeyUpdate.X86_64
