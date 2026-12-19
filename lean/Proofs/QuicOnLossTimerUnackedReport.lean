import Expected.QuicOnLossTimerUnackedReport
namespace Quic.OnLossTimer.Registered
open Quic.Baseline (Address Equal)
open Quic.Put24.Contract (Profile Load)
open Quic.CryptoUnacked (Model Public Access Committed Borrowed Allowed workBound requirements)


variable {pr : Profile} {m : Model pr} {l : Load pr} {key : Public}
  {s s' t t' : m.State} {es fs : List Access}

theorem unacked_report (h : Equal (requirements m)) (entry : m.entry l s)
    (pv : m.key l s = key) :
    ∃ es t, UnackedReport m l key s es t := by
  obtain ⟨es,t,run⟩ := h.terminationAndBounds.1 l s entry
  obtain ⟨borrow,_,bounds⟩ := h.memoryBounds l s es t entry run
  subst key
  exact ⟨es,t,entry,rfl,run,h.terminationAndBounds.2 l s es t entry run,borrow,bounds,
    h.commitPropagation l s es t entry run,h.callingConvention.2 l s es t entry run,
    h.interactionReference l s es t entry run⟩

theorem UnackedReport.same (r : UnackedReport m l key s es t)
    (r' : UnackedReport m l key s' fs t') (h : Equal (requirements m)) : es = fs :=
  h.publicControlAndAddresses l l s s' es fs t t' r.entry r'.entry r.run r'.run
    (r.view.trans r'.view.symm)

theorem probe_value (p : Buffers) (m : HeapAlloc.Bytes) (pr : Profile) (r : SentRing)
    {q : SetLossTimer.Space} (nonapp : q ≠ .application) :
    CryptoUnacked.expected (r.layout p pr q) (sentWord p m q) r.slots =
      (probeFields p m q r).sent := by
  simp only [probeFields,requestProbe,if_neg nonapp]
  rfl

end Quic.OnLossTimer.Registered
