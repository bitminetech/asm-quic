import Expected.QuicCrxCompactX86_64
import Proofs.QuicCrxCompactReference
import Proofs.QuicCrxCompactGeometry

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

private theorem nonzeroRows : ∀ i : Fin rows.length, 0 < rows[i].2.1.length := by
  decide +kernel

private theorem rowLengths : ∀ i : Fin rows.length, rows[i].2.2.len = rows[i].2.1.length := by
  decide +kernel

theorem fetchImage {base : Word} {s : State} (image : Image base s) (j : Fin rows.length)
    (pc : s.cpu.rip = offset base rows[j].1) :
    fetch base s.cpu = some rows[j].2.2 ∧ ∀ i < rows[j].2.2.len, s.executable (offset s.cpu.rip i) := by
  let start := rows[j].1
  let bytes := rows[j].2.1
  let ins := rows[j].2.2
  obtain ⟨widthEq, decoder, linked⟩ := checkedTable j
  change width start = bytes.length at widthEq
  change decode bytes = some ins at decoder
  change (x86Bytes.drop start).take bytes.length = bytes at linked
  have numeric : start + bytes.length ≤ x86Bytes.length := by
    have eq := congrArg List.length linked
    simp only [List.length_take, List.length_drop] at eq
    have nonempty : 0 < bytes.length := nonzeroRows j
    omega
  have size : x86Bytes.length = 333 := rfl
  have insWidth : ins.len = bytes.length := rowLengths j
  have addressEq : (s.cpu.rip - base).toNat = start := by
    rw [pc]
    have eq : offset base start - base = BitVec.ofNat 64 start := by unfold offset; bv_omega
    rw [eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have byteAt (i : Nat) (within : i < bytes.length) :
      UInt8.ofBitVec (s.cpu.mem.read (offset s.cpu.rip i)) = bytes[i] := by
    rw [pc, offsetAdd]
    have loaded := (image ⟨start+i, by omega⟩).1
    rw [loaded]
    have same := congrArg (fun l : List UInt8 => l[i]?) linked
    dsimp only at same
    rw [List.getElem?_take, if_pos within, List.getElem?_drop,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem within] at same
    exact Option.some.inj same
  have allBytes : (List.range bytes.length).map (fun i =>
      UInt8.ofBitVec (s.cpu.mem.read (offset s.cpu.rip i))) = bytes := by
    apply List.ext_getElem
    · simp
    · intro i left right
      rw [List.getElem_map, List.getElem_range]
      exact byteAt i right
  refine ⟨?_, ?_⟩
  · unfold fetch
    rw [addressEq, widthEq, allBytes, decoder]
  · intro i hi
    change i < ins.len at hi
    rw [insWidth] at hi
    rw [pc, offsetAdd]
    exact (image ⟨start+i, by omega⟩).2

theorem deterministic (base stop : Word) : Determinate (step base stop) := by
  intro s a b t u left right
  obtain ⟨_, _, i, fa, _, ea, ta⟩ := left
  obtain ⟨_, _, j, fb, _, eb, tb⟩ := right
  cases Option.some.inj (fa.symm.trans fb)
  exact ⟨ea.trans eb.symm, ta.trans tb.symm⟩

theorem stopped (h : s.cpu.rip = stop) (o : Observation) (t : State) :
    ¬ step base stop s o t := fun step => step.1 h

end Quic.CrxCompact.X86_64
