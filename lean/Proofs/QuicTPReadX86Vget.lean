import Proofs.QuicTPReadOperands
import Proofs.QuicVgetX86_64

namespace Quic.TPRead.X86_64.Decoder

open Quic.Vget Quic.Vget.X86_64

theorem same_length {base : Word} {s t u : X86.Cpu} {es fs : List TraceEvent}
    (left : Fetched base s es t) (right : Fetched base s fs u)
    (lengths : es.length = fs.length) : t = u := by
  induction left generalizing u fs with
  | done => cases right <;> simp_all
  | next _ step _ ih =>
    cases right with
    | done => simp at lengths
    | next _ step' tail =>
      cases Option.some.inj (step.symm.trans step')
      exact ih tail (Nat.succ.inj lengths)

theorem run {base : Word} {s : X86.Cpu} (e : Entry base s) :
    ∃ u, Fetched base s (expectedTrace base s) u ∧
      u.mem = referenceMemory s ∧ NormalReturn s u ∧
      (expectedTrace base s).length ≤ expectedSteps ∧
      ∀ v, Fetched base s (expectedTrace base s) v → u = v := by
  have contract : Contract := equal.referenceStatus
  obtain ⟨u,steps,mem,ret,bound⟩ := contract base s e
  exact ⟨u,steps,mem,ret,bound,fun _ h => same_length steps h rfl⟩

theorem paired {base : Word} {s t : X86.Cpu} {a b : Wire}
    (es : Entry base s) (et : Entry base t)
    (arg : input s = input t) (ptr : availablePtr s = availablePtr t)
    (out : output s = output t) (stack : s.regs.rsp = t.regs.rsp)
    (ret : s.mem.readSize .q s.regs.rsp = t.mem.readSize .q t.regs.rsp)
    (left : Stores s.mem.read (input s) (window a))
    (right : Stores t.mem.read (input t) (window b))
    (cs : (available s).toNat = (window a).length)
    (ct : (available t).toNat = (window b).length)
    (size : a.length = b.length) (tag : TPRead.width a = TPRead.width b) :
    ∃ log u v, Fetched base s log u ∧ Fetched base t log v ∧
      NormalReturn s u ∧ NormalReturn t v ∧ u.mem = referenceMemory s ∧
      v.mem = referenceMemory t ∧ log.length ≤ expectedSteps := by
  have count : available s = available t := by
    apply BitVec.eq_of_toNat_eq
    rw [cs,ct,copy_size,copy_size,size]
  have same : selectedWidth s = selectedWidth t :=
    (scratch_width left cs).trans (tag.trans (scratch_width right ct).symm)
  have logs := public_trace base base s t es et rfl arg ptr out stack ret count same
  obtain ⟨u,ls,ms,rs,bound,_⟩ := run es
  obtain ⟨v,lt,mt,rt,_⟩ := run et
  rw [← logs] at lt
  exact ⟨_,u,v,ls,lt,rs,rt,ms,mt,bound⟩

end Quic.TPRead.X86_64.Decoder
