import Expected.QuicTPIntX86_64WriterTrace
import Proofs.QuicTPIntX86_64WriterCall
import Proofs.QuicTPIntX86_64WriterSetup
import Proofs.QuicVputX86_64

namespace Quic.TPInt.X86_64

open X86

theorem Fetched.unique {base : Val} {s t u : Cpu} {pcs : List Val}
    (a : Fetched base s pcs t) (b : Fetched base s pcs u) : t = u := by
  induction a generalizing u with
  | done =>
    cases b
    rfl
  | next _ fetch _ ih =>
    cases b with
    | next _ fetched b =>
      have op := Option.some.inj (fetch.symm.trans fetched)
      cases op
      exact ih b

theorem writer_trace_equal : WriterTraceExpected := by
  intro base stage s t es et stack width a b obsA obsB
  obtain ⟨i,r,runI,enteredI,leafI⟩ := obsA
  obtain ⟨j,q,runJ,enteredJ,leafJ⟩ := obsB
  obtain ⟨i',runI',eqI⟩ := writer_setup_equal base stage s es.pc es.live es.image es.codeStack es.targetCanonical
  obtain ⟨j',runJ',eqJ⟩ := writer_setup_equal base stage t et.pc et.live et.image et.codeStack et.targetCanonical
  have hi := (runI.unique runI').trans eqI
  have hj := (runJ.unique runJ').trans eqJ
  let resume := address base (writerSetupOffset stage+39)
  obtain ⟨vi,ci,ri⟩ := writer_slots s.mem s.regs.rsp s.regs.rsi s.regs.rdi resume
  obtain ⟨vj,cj,rj⟩ := writer_slots t.mem t.regs.rsp t.regs.rsi t.regs.rdi resume
  have same : Quic.Vput.X86_64.PublicEquivalent (writerBase base) (writerBase base) i j := by
    refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [hi,hj]; exact congrArg (fun sp : Val => sp+64) stack
    · rw [hi,hj]; exact congrArg (fun sp : Val => sp+72) stack
    · rw [hi,hj]; exact congrArg (fun sp : Val => sp+80) stack
    · rw [hi,hj]; exact congrArg (fun sp : Val => sp-8) stack
    · rw [hi,hj]; exact ri.trans rj.symm
    · unfold Quic.Vput.X86_64.value
      rw [hi,hj]
      exact (congrArg Quic.Vput.widthClass vi).trans (width.trans (congrArg Quic.Vput.widthClass vj).symm)
    · unfold Quic.Vput.X86_64.available
      rw [hi,hj]
      exact ci.trans cj.symm
  have equality := Quic.Vput.X86_64.equal.publicControlAndAddresses _ _ _ _ enteredI enteredJ same
  rw [leafI,leafJ] at equality
  exact Option.some.inj equality

end Quic.TPInt.X86_64
