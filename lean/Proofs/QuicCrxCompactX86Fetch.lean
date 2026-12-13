import Expected.QuicCrxCompactX86_64
import Proofs.QuicCrxCompactReference

namespace Quic.CrxCompact.X86_64

open X86

set_option maxRecDepth 8192

theorem byteIdentity : rows.flatMap (·.2.1) = x86Bytes := by decide +kernel

def checkedRows : Prop :=
  ∀ j : Fin rows.length,
    let (start, bytes, instruction) := rows[j]
    width start = bytes.length ∧ decode bytes = some instruction ∧
      (x86Bytes.drop start).take bytes.length = bytes

theorem checkedTable : checkedRows := by
  unfold checkedRows
  decide +kernel

theorem deterministic (base stop : Word) : Determinate (step base stop) := by
  intro s a b t u left right
  obtain ⟨_, _, i, fa, _, ea, ta⟩ := left
  obtain ⟨_, _, j, fb, _, eb, tb⟩ := right
  cases Option.some.inj (fa.symm.trans fb)
  exact ⟨ea.trans eb.symm, ta.trans tb.symm⟩

theorem stopped (h : s.cpu.rip = stop) (o : Observation) (t : State) :
    ¬ step base stop s o t := fun step => step.1 h

end Quic.CrxCompact.X86_64
