import Proofs.QuicStreamTellCreditData
import Proofs.QuicStreamCreditBaseline

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

theorem creditComplete {p : Profile} {c : StreamCredit.Model p} {l : Load p}
    {s t : c.State} {es : CreditLog} (v : Equal (StreamCredit.requirements c))
    (e : c.entry l s) (run : c.run l s es t) : StreamCredit.Completed c l s es t :=
  ⟨v.referenceStatus l s es t e run,v.referenceOutput l s es t e run,
    (v.memoryBounds l s es t e run).1,(v.memoryBounds l s es t e run).2,
    v.callingConvention.2 l s es t e run,v.terminationAndBounds.2 l s es t e run,
    v.noBorrowedPendingAccess l s es t e run⟩

end Quic.StreamTell.Registered
