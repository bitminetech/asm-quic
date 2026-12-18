import Proofs.QuicRecordSentRecordLink

namespace Quic.RecordSent.Registered

open Quic.Baseline Quic.Put24.Contract
open Quic.RecordAt.Registered (Machine trace)

theorem recordDispatch {p : Profile} (m : Machine p) (verified : Equal m.Requirements)
    (l : Load p) (s : m.State) {x : Quic.RecordSent.Input} (valid : Valid x)
    (entry : m.admitted l s) (input : m.input s = lookupInput x)
    (k : Quic.RecordAt.Registered.Public) (publicKey : m.publicKey l s = k) :
    ∃ t, m.fetched l s (trace p k) t ∧ m.returned l s t ∧
      m.memory t = m.store s (BitVec.ofNat 64 x.record) ∧ m.frame s t := by
  have termination : m.Execution := verified.terminationAndBounds
  obtain ⟨t,path⟩ := termination.1 l s entry
  have out : m.Output s t := verified.referenceOutput l s _ t entry path
  have back : m.returned l s t := verified.callingConvention.2 l s _ t entry path
  rw [publicKey] at path
  have mem := out.1
  rw [Machine.word,input,valid.slot] at mem
  exact ⟨t,path,back,mem,out.2.1⟩

end Quic.RecordSent.Registered
