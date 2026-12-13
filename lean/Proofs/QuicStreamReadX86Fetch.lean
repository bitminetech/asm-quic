import Expected.QuicStreamReadX86_64
import Proofs.QuicStreamReadGeometry

namespace Quic.StreamRead.X86_64

open X86 Quic.Baseline Quic.Put24.Contract
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def atSite (base : Address) (i : Fin offsets.length) : Address :=
  address base offsets[i.val]

theorem fetchAt {base : Address} {s : State} (loaded : Image base s)
    (i : Fin offsets.length) (pc : s.cpu.rip = atSite base i) :
    fetch base s.cpu = some (encodings[i.val]'(by exact i.isLt)).2 := by
  let off := offsets[i.val]
  let bytes := (encodings[i.val]'(by exact i.isLt)).1
  have check : ∀ j : Fin offsets.length,
      offsets[j.val] < 2^64 ∧
      width offsets[j.val] = (encodings[j.val]'(by exact j.isLt)).1.length ∧
      offsets[j.val] + (encodings[j.val]'(by exact j.isLt)).1.length ≤ image.length ∧
      (image.drop offsets[j.val]).take (encodings[j.val]'(by exact j.isLt)).1.length =
        (encodings[j.val]'(by exact j.isLt)).1 ∧
      decoder (encodings[j.val]'(by exact j.isLt)).1 =
        some (encodings[j.val]'(by exact j.isLt)).2 := by
    decide +kernel
  obtain ⟨hn, hw, hf, hs, hd⟩ := check i
  unfold fetch
  change s.cpu.rip = address base off at pc
  have relative : (s.cpu.rip - base).toNat = off := by
    rw [pc]
    unfold address
    rw [BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  rw [relative, hw]
  change decoder ((List.range bytes.length).map
    (fun j => UInt8.ofBitVec (s.cpu.mem.read (address s.cpu.rip j)))) = _
  have same : (List.range bytes.length).map
        (fun j => UInt8.ofBitVec (s.cpu.mem.read (address s.cpu.rip j))) = bytes := by
    change (image.drop off).take bytes.length = bytes at hs
    apply Eq.trans ?_ hs
    apply List.ext_getElem
    · have hf' : off + bytes.length ≤ image.length := hf
      simp only [List.length_map, List.length_range, List.length_take, List.length_drop]
      rw [Nat.min_eq_left (show bytes.length ≤ image.length - off by omega)]
    · intro j h1 h2
      have hj : j < bytes.length := by simpa using h1
      have hf' : off + bytes.length ≤ image.length := hf
      rw [List.getElem_map, List.getElem_range, pc, address_add, (loaded _ (by omega)).1,
        List.getElem_take, List.getElem_drop]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show off+j < image.length by omega)]
  rw [same]
  exact hd


theorem Steps.deterministic {base stop : Address} {s t u : State} {es fs : List Access}
    (left : Steps base stop s es t) (right : Steps base stop s fs u) :
    es = fs ∧ t = u := by
  induction left generalizing fs u with
  | returned _ ret _ =>
    cases right with
    | returned => exact ⟨rfl, rfl⟩
    | step apart => exact False.elim (apart ret)
  | step apart _ fetched _ _ ih =>
    cases right with
    | returned _ ret => exact False.elim (apart ret)
    | step _ _ fetched' _ tail' =>
      cases Option.some.inj (fetched.symm.trans fetched')
      obtain ⟨rfl, rfl⟩ := ih tail'
      exact ⟨rfl, rfl⟩

theorem encodedWidth (i : Fin offsets.length) :
    (encodings[i.val]'(by exact i.isLt)).2.len =
       (encodings[i.val]'(by exact i.isLt)).1.length := by
  exact (show ∀ j : Fin offsets.length,
    (encodings[j.val]'(by exact j.isLt)).2.len = (encodings[j.val]'(by exact j.isLt)).1.length
    from by decide +kernel) i

theorem encodedWithin (i : Fin offsets.length) :
    offsets[i.val] + (encodings[i.val]'(by exact i.isLt)).2.len ≤ image.length := by
  exact (show ∀ j : Fin offsets.length,
    offsets[j.val] + (encodings[j.val]'(by exact j.isLt)).2.len ≤ image.length
    from by decide +kernel) i

inductive Walk (base stop : Address) : List Access → State → State → Prop where
  | nil (s : State) : Walk base stop [] s s
  | cons {s t u : State} {i : Fin offsets.length} {es : List Access}
      (pc : s.cpu.rip = atSite base i) (loaded : Image base s)
      (live : s.cpu.ms = none) (notReturn : s.cpu.rip ≠ stop)
      (step : {s with cpu := X86.step (encodings[i.val]'(by exact i.isLt)).2 s.cpu} = t)
      (tail : Walk base stop es t u) :
      Walk base stop (observe (encodings[i.val]'(by exact i.isLt)).2 s.cpu :: es) s u

theorem Walk.append {base stop : Address} {s t u : State} {es fs : List Access}
    (first : Walk base stop es s t) (rest : Walk base stop fs t u) :
    Walk base stop (es ++ fs) s u := by
  induction first with
  | nil => exact rest
  | cons pc img live within head _ ih =>
    exact .cons pc img live within head (ih rest)

theorem Walk.execute {base stop : Address} {s t : State} {es : List Access}
    (walk : Walk base stop es s t) (ret : t.cpu.rip = stop) (live : t.cpu.ms = none) :
    Steps base stop s es t := by
  induction walk with
  | nil => exact .returned _ ret live
  | @cons s _ _ i _ pc img running within head _ ih =>
    have exec : ∀ j < (encodings[i.val]'(by exact i.isLt)).2.len,
        s.executable (address s.cpu.rip j) := by
      intro j hi
      rw [pc, atSite, address_add]
      have bound := encodedWithin i
      exact (img _ (by omega)).2
    rw [← head] at ih
    exact .step within running (fetchAt img _ pc) exec (ih ret live)

structure Ready (base stop : Address) (s : State) : Prop where
  loaded : Image base s
  live : s.cpu.ms = none
  apart : ∀ i : Fin offsets.length, atSite base i ≠ stop
  canonical : ∀ i : Fin offsets.length, canonical (atSite base i) = true

theorem atStep {base stop : Address} {s : State} {t : Cpu}
    {i : Fin offsets.length} {e : Access}
    (ready : Ready base stop s) (pc : s.cpu.rip = atSite base i)
    (event : observe (encodings[i.val]'(by exact i.isLt)).2 s.cpu = e)
    (effect : X86.step (encodings[i.val]'(by exact i.isLt)).2 s.cpu = t) :
    Walk base stop [e] s {s with cpu := t} := by
  rw [← event]
  exact .cons pc ready.loaded ready.live (pc ▸ ready.apart i)
    (congrArg (fun u => {s with cpu := u}) effect) (.nil _)

def site (base : Address) (i : Nat) : Address := address base offsets[i]!

theorem atSite_eq (base : Address) (i : Fin offsets.length) : atSite base i = site base i.val := by
  unfold atSite site
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]
  rfl

theorem stepLocal {base stop : Address} {s : State} {t : Cpu} {i : Nat}
    (hi : i < offsets.length) (ready : Ready base stop s) (here : s.cpu.rip = site base i)
    {ins : Instr} (dec : (encodings[i]'(by exact hi)).2 = ins)
    {event : Access} (obs : observe ins s.cpu = event)
    (eff : X86.step ins s.cpu = t) : Walk base stop [event] s {s with cpu := t} := by
  exact atStep (i := ⟨i,hi⟩) ready ((atSite_eq base _).symm ▸ here)
    (dec.symm ▸ obs) (dec.symm ▸ eff)

end Quic.StreamRead.X86_64
