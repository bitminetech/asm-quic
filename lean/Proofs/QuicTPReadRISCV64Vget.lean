import Proofs.QuicTPReadOperands
import Proofs.QuicVgetRISCV64

noncomputable section

namespace Quic.TPRead.RISCV64.Decoder

open Quic.Vget Quic.Vget.RISCV64
open Quic.RISCV64.LinuxRAM

theorem same_length {base : Word} {s t u : RAMMachine} {es fs : List TraceEvent}
    (left : Fetched base s es t) (right : Fetched base s fs u)
    (lengths : es.length = fs.length) : t = u := by
  induction left generalizing u fs with
  | done => cases right <;> simp_all
  | next _ step _ ih =>
    cases right with
    | done => simp at lengths
    | next _ step' tail =>
      rw [step] at step'
      cases step'
      exact ih tail (Nat.succ.inj lengths)

theorem run {s : Quic.Vget.RISCV64.Context} (e : Entry s) :
    ∃ u, Fetched s.base s.initial (expectedTrace s) u ∧
      u.mem = referenceMemory s ∧ NormalReturn s u ∧
      (expectedTrace s).length ≤ expectedSteps ∧
      ∀ v, Fetched s.base s.initial (expectedTrace s) v → u = v := by
  have contract : Contract := equal.referenceStatus
  obtain ⟨u,steps,mem,ret,bound⟩ := contract s e
  exact ⟨u,steps,mem,ret,bound,fun _ h => same_length steps h rfl⟩

theorem paired {s t : Quic.Vget.RISCV64.Context} {a b : Wire}
    (es : Entry s) (et : Entry t)
    (base : s.base = t.base) (arg : s.input = t.input) (ptr : s.capacity = t.capacity)
    (out : s.output = t.output) (ret : s.target = t.target)
    (left : Stores (readByte s) s.input (window a))
    (right : Stores (readByte t) t.input (window b))
    (cs : (available s).toNat = (window a).length)
    (ct : (available t).toNat = (window b).length)
    (size : a.length = b.length) (tag : TPRead.width a = TPRead.width b) :
    ∃ log u v, Fetched s.base s.initial log u ∧ Fetched t.base t.initial log v ∧
      NormalReturn s u ∧ NormalReturn t v ∧ u.mem = referenceMemory s ∧
      v.mem = referenceMemory t ∧ log.length ≤ expectedSteps := by
  have count : available s = available t := by
    apply BitVec.eq_of_toNat_eq
    rw [cs,ct,copy_size,copy_size,size]
  have same : selectedWidth s = selectedWidth t :=
    (scratch_width left cs).trans (tag.trans (scratch_width right ct).symm)
  have logs := public_trace s t es et base arg ptr out ret count same
  obtain ⟨u,ls,ms,rs,bound,_⟩ := run es
  obtain ⟨v,lt,mt,rt,_⟩ := run et
  rw [← logs] at lt
  exact ⟨_,u,v,ls,lt,rs,rt,ms,mt,bound⟩

end Quic.TPRead.RISCV64.Decoder
