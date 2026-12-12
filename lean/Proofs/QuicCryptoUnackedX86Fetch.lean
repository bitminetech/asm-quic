import Expected.QuicCryptoUnackedX86_64Baseline
import Proofs.QuicCryptoUnackedGeometry

namespace Quic.CryptoUnacked.X86_64

open X86 Baseline

def atSite (base : Address) (i : Fin offsets.length) : Address :=
  address base offsets[i.val]

theorem fetchAt {base : Address} {s : Cpu} (loaded : HasImage base s.mem)
    (i : Fin offsets.length) (pc : s.rip = atSite base i) :
    fetch base s = some (encodings[i.val]'(by exact i.isLt)).2 := by
  let off := offsets[i.val]
  let bytes := (encodings[i.val]'(by exact i.isLt)).1
  have check : ∀ j : Fin offsets.length,
      offsets[j.val] < 2^64 ∧
      width offsets[j.val] = (encodings[j.val]'(by exact j.isLt)).1.length ∧
      offsets[j.val] + (encodings[j.val]'(by exact j.isLt)).1.length ≤ image.length ∧
      (image.drop offsets[j.val]).take (encodings[j.val]'(by exact j.isLt)).1.length =
        (encodings[j.val]'(by exact j.isLt)).1 ∧
      decode (encodings[j.val]'(by exact j.isLt)).1 =
        some (encodings[j.val]'(by exact j.isLt)).2 := by
    decide +kernel
  obtain ⟨hn, hw, hf, hs, hd⟩ := check i
  unfold fetch
  change s.rip = address base off at pc
  have relative : (s.rip - base).toNat = off := by
    rw [pc]
    unfold address
    rw [BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  rw [relative, hw]
  change decode ((List.range bytes.length).map
    (fun j => UInt8.ofBitVec (s.mem.read (address s.rip j)))) = _
  have same : (List.range bytes.length).map
        (fun j => UInt8.ofBitVec (s.mem.read (address s.rip j))) = bytes := by
    change (image.drop off).take bytes.length = bytes at hs
    apply Eq.trans ?_ hs
    apply List.ext_getElem
    · have hf' : off + bytes.length ≤ image.length := hf
      simp only [List.length_map, List.length_range, List.length_take, List.length_drop]
      rw [Nat.min_eq_left (show bytes.length ≤ image.length - off by omega)]
    · intro j h1 h2
      have hj : j < bytes.length := by simpa using h1
      have hf' : off + bytes.length ≤ image.length := hf
      rw [List.getElem_map, List.getElem_range, pc, address_add, loaded _ (by omega),
        List.getElem_take, List.getElem_drop]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show off+j < image.length by omega)]
  rw [same]
  exact hd

theorem deterministic {base stop : Address} {s t u : Cpu} {es fs : List Access}
    (left : Executes base stop es s t) (right : Executes base stop fs s u) :
    es = fs ∧ t = u := by
  induction left generalizing fs u with
  | done s ret =>
    cases right with
    | done => exact ⟨rfl, rfl⟩
    | next _ next => exact False.elim (next ret)
  | next live next fetch tail ih =>
    cases right with
    | done _ ret => exact False.elim (next ret)
    | next _ _ fetch' tail' =>
      cases Option.some.inj (fetch.symm.trans fetch')
      obtain ⟨rfl, rfl⟩ := ih tail'
      exact ⟨rfl, rfl⟩

inductive Walk (base stop : Address) : List Access → Cpu → Cpu → Prop where
  | nil (s : Cpu) : Walk base stop [] s s
  | cons {s t u : Cpu} {i : Fin offsets.length} {es : List Access}
      (pc : s.rip = atSite base i) (loaded : HasImage base s.mem)
      (live : s.ms = none) (notReturn : s.rip ≠ stop)
      (step : step (encodings[i.val]'(by exact i.isLt)).2 s = t)
      (tail : Walk base stop es t u) :
      Walk base stop (observe (encodings[i.val]'(by exact i.isLt)).2 s :: es) s u

theorem Walk.append {base stop : Address} {s t u : Cpu} {es fs : List Access}
    (first : Walk base stop es s t) (rest : Walk base stop fs t u) :
    Walk base stop (es ++ fs) s u := by
  induction first with
  | nil => exact rest
  | cons pc img live within head _ ih =>
    exact .cons pc img live within head (ih rest)

theorem Walk.execute {base stop : Address} {s t : Cpu} {es : List Access}
    (walk : Walk base stop es s t) (ret : t.rip = stop) : Executes base stop es s t := by
  induction walk with
  | nil => exact .done _ ret
  | cons pc img live within head _ ih =>
    rw [← head] at ih
    exact .next live within (fetchAt img _ pc) (ih ret)

structure Ready (base stop : Address) (s : Cpu) : Prop where
  loaded : HasImage base s.mem
  live : s.ms = none
  apart : ∀ i : Fin offsets.length, atSite base i ≠ stop

theorem atStep {base stop : Address} {s t : Cpu} {i : Fin offsets.length} {e : Access}
    (ready : Ready base stop s) (pc : s.rip = atSite base i)
    (event : observe (encodings[i.val]'(by exact i.isLt)).2 s = e)
    (effect : step (encodings[i.val]'(by exact i.isLt)).2 s = t) :
    Walk base stop [e] s t := by
  rw [← event]
  exact .cons pc ready.loaded ready.live (pc ▸ ready.apart i) effect (.nil _)

end Quic.CryptoUnacked.X86_64
