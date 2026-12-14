import Expected.QuicSetLossTimerRFCX86_64Amplification
import Proofs.QuicSetLossTimerRFCX86_64CreditPrefix
import Proofs.QuicSetLossTimerRFCX86_64CreditBody

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86

theorem Fetched.append (head : Fetched base s first u) (tail : Fetched base u last t) :
    Fetched base s (first ++ last) t := by
  induction head with
  | done => exact tail
  | next running fetched rest ih => exact .next running fetched (ih tail)

theorem amplification_equal : AmplificationExpected := by
  intro base s live pc img allowed commit
  obtain ⟨u, fetched, destination, running, regs, mem, ambient⟩ :=
    credit_prefix_equal base s live pc img allowed
  by_cases credit : needsCredit s
  · have loc : u.rip = base + 116 := by simpa only [if_pos credit] using destination
    obtain ⟨t, ran, alive, destination, finalMem, rbx, rsp, r12, r13, finalAmbient⟩ :=
      credit_body_equal base u running loc (mem.symm ▸ img) commit
    have trace : creditBodyTrace base u = creditBodyTrace base s := by simp [creditBodyTrace, regs]
    refine ⟨t, ?_, alive, ?_, finalMem.trans mem, ?_, ?_, ?_, ?_, finalAmbient.trans ambient⟩
    · simpa only [amplificationTrace, if_pos credit, trace] using fetched.append ran
    · simpa [creditBlocked, credit, creditRead, creditSent, regs, mem] using destination
    · simpa only [regs] using rbx
    · simpa only [regs] using rsp
    · simpa only [regs] using r12
    · simpa only [regs] using r13
  · refine ⟨u, ?_, running, ?_, mem, ?_, ?_, ?_, ?_, ambient⟩
    · simpa only [amplificationTrace, if_neg credit, List.append_nil] using fetched
    · simpa [creditBlocked, credit] using destination
    all_goals rw [regs]

end Quic.SetLossTimer.RFC9002.X86_64
