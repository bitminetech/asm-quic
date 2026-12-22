import Expected.QuicKeyUpdateARM64Outcome

namespace Quic.KeyUpdate.ARM64
open Arm64 Quic.Baseline
open Quic.ExpandLabel.ARM64 (OS)

def RunTo (os : OS) (base : Address) (s out : State) (log : Trace) : Prop :=
  ∃ a b c d e f g h i j k l m n u v,
    Path base s log.initial a ∧ log.initial.length = 20 ∧
    Quic.Copy.ARM64.Executes (copyPC base) log.save a b ∧ log.save.length = 42 ∧
    Path base b log.promote c ∧ log.promote.length = 13 ∧
    Quic.Copy.ARM64.Executes (copyPC base) log.move c d ∧ log.move.length = 42 ∧
    Path base d log.start e ∧ log.start.length = 13 ∧
    Update os base e f log.client ∧ Path base f log.first g ∧ log.first.length = 11 ∧
    Quic.Copy.ARM64.Executes (copyPC base) log.copyClient g h ∧ log.copyClient.length = 30 ∧
    Path base h log.repeatStep i ∧ log.repeatStep.length = 15 ∧
    Update os base i j log.server ∧ Path base j log.second k ∧ log.second.length = 11 ∧
    Quic.Copy.ARM64.Executes (copyPC base) log.copyServer k l ∧ log.copyServer.length = 30 ∧
    Path base l log.setup m ∧ log.setup.length = 16 ∧
    Call os base m n log.tx ∧ Path base n log.restore u ∧ log.restore.length = 3 ∧
    Next os base u v log.next ∧ Path base v log.final out ∧ log.final.length = 14 ∧
    out.status = .Running ∧ out.pc = reg s 30 ∧ out.sp = s.sp ∧
    reg out 0 = reg s 19 + 1944 ∧
    (∀ r : Fin 11, reg out (BitVec.ofNat 5 (19+r.val)) = reg s (BitVec.ofNat 5 (19+r.val))) ∧
    Post (bottom s) 1824 (pointers base s) s.mem.read8 out.mem.read8

end Quic.KeyUpdate.ARM64
