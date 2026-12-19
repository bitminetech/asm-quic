import Proofs.QuicTPReadOperands
import Proofs.QuicVgetARM64

namespace Quic.TPRead.ARM64.Decoder

open Quic.Vget Quic.Vget.ARM64

theorem same_length {base : Word} {s t u : Arm64.State} {es fs : List TraceEvent}
    (left : Fetched (program base) s es t) (right : Fetched (program base) s fs u)
    (lengths : es.length = fs.length) : t = u := by
  induction left generalizing u fs with
  | done => cases right <;> simp_all
  | next _ step _ ih =>
    cases right with
    | done => simp at lengths
    | next _ step' tail =>
      cases Option.some.inj (step.symm.trans step')
      exact ih tail (Nat.succ.inj lengths)

theorem run {base : Word} {s : Arm64.State} (e : Entry base s) :
    ∃ u, Fetched (program base) s (expectedTrace base s) u ∧
      u.mem = referenceMemory s ∧ NormalReturn s u ∧
      (expectedTrace base s).length ≤ expectedSteps ∧
      ∀ v, Fetched (program base) s (expectedTrace base s) v → u = v := by
  have contract : Contract := equal.referenceStatus
  obtain ⟨u,steps,mem,ret,bound⟩ := contract base s e
  exact ⟨u,steps,mem,ret,bound,fun _ h => same_length steps h rfl⟩

theorem paired {base : Word} {s t : Arm64.State} {a b : Wire}
    (es : Entry base s) (et : Entry base t)
    (arg : input s = input t) (ptr : availablePtr s = availablePtr t)
    (out : output s = output t) (ret : s.readReg64 (.gpr 30) = t.readReg64 (.gpr 30))
    (left : Stores s.mem.read8 (input s) (window a))
    (right : Stores t.mem.read8 (input t) (window b))
    (cs : (available s).toNat = (window a).length)
    (ct : (available t).toNat = (window b).length)
    (size : a.length = b.length) (tag : TPRead.width a = TPRead.width b) :
    ∃ log u v, Fetched (program base) s log u ∧ Fetched (program base) t log v ∧
      NormalReturn s u ∧ NormalReturn t v ∧ u.mem = referenceMemory s ∧
      v.mem = referenceMemory t ∧ log.length ≤ expectedSteps := by
  have count : available s = available t := by
    apply BitVec.eq_of_toNat_eq
    rw [cs,ct,copy_size,copy_size,size]
  have same : selectedWidth s = selectedWidth t :=
    (scratch_width left cs).trans (tag.trans (scratch_width right ct).symm)
  have logs := public_trace base base s t es et rfl arg ptr out ret count same
  obtain ⟨u,ls,ms,rs,bound,_⟩ := run es
  obtain ⟨v,lt,mt,rt,_⟩ := run et
  rw [← logs] at lt
  exact ⟨_,u,v,ls,lt,rs,rt,ms,mt,bound⟩

end Quic.TPRead.ARM64.Decoder
