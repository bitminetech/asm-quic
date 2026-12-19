import Proofs.QuicTPReadGate

namespace Quic.TPRead.Registered

variable {c : Context} {q : Pending} {key : Nat} {wire v xs : Wire}

def optionOK (c : Context) (key : Nat) (v : Wire) : Bool :=
  if key = 12 then v.isEmpty else !c.server

theorem optionAccept (kind : key = 12 ∨ key = 13) (fresh : key ∉ q.seen) :
    accept c q key v =
      if optionOK c key v then some {q with seen := key :: q.seen} else none := by
  rcases kind with rfl|rfl
  · rw [(marked_accept fresh).1 rfl]
    cases v <;> rfl
  · rw [(marked_accept fresh).2 rfl]
    cases h : c.server <;> simp [optionOK,h]

theorem optionPublic {d : Context} {w : Wire} (ctx : PublicContext c d) (sz : v.length = w.length) :
    optionOK c key v = optionOK d key w := by
  have eq : v.isEmpty = w.isEmpty := by
    cases v <;> cases w <;> simp_all
  rw [optionOK,optionOK,ctx.server,eq]

theorem parseField (ok : field wire = some (key,v,xs)) :
    parse c (wire.length/2) q wire =
      (accept c q key v).bind (fun next => parse c (xs.length/2) next xs) := by
  have le := field_bound ok
  have fuel : wire.length / 2 = (wire.length / 2 - 1) + 1 := by omega
  rw [fuel]
  cases wire with
  | nil => simp at le
  | cons b bs =>
    rw [parse,ok]
    simp only [bind,Option.bind]
    cases accept c q key v with
    | none => rfl
    | some next => exact enough c xs next _ _ (by omega) (by omega)

theorem rejectedField (ok : field wire = some (key,v,xs)) (bad : accept c q key v = none) :
    parse c (wire.length/2) q wire = none := by
  rw [parseField ok,bad];rfl

theorem acceptedField {next : Pending} (ok : field wire = some (key,v,xs))
    (pass : accept c q key v = some next) :
    parse c (wire.length/2) q wire = parse c (xs.length/2) next xs := by
  rw [parseField ok,pass];rfl

theorem matchingValue {d : Context} {y : Wire} (pub : PublicWire c d wire y)
    (ok : field wire = some (key,v,xs)) :
    ∃ w ys, field y = some (key,w,ys) ∧ v.length = w.length ∧
      publicValue c key v = publicValue d key w ∧ PublicWire c d xs ys := by
  cases pub with
  | stop _ l _ => rw [ok] at l;contradiction
  | next _ l r sz val tail =>
    rw [ok] at l
    cases l
    exact ⟨_,_,r,sz,val,tail⟩

end Quic.TPRead.Registered
