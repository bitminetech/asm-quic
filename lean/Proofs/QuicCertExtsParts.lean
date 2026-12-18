import Proofs.QuicCertExtsOID

namespace Quic.CertExts
open EthLib.Serialization
open EthLib.Networking.Libp2p.Tls

def criticalOK (v : Der.Value) : Prop :=
  v.tag = 1 ∧ v.content.data.toList = [255]

instance (v : Der.Value) : Decidable (criticalOK v) := by
  unfold criticalOK
  infer_instance

theorem critical_iff (v : Der.Value) :
    Der.boolean v = .ok true ↔ criticalOK v := by
  unfold Der.boolean criticalOK
  by_cases tag : v.tag = 1
  · simp only [tag,bne_self_eq_false,Bool.false_eq_true,if_false,true_and]
    cases v.content.data.toList with
    | nil => exact iff_of_false (by intro h; cases h) (by intro h; cases h)
    | cons a xs =>
      cases xs with
      | cons =>
        by_cases ha : a = 0 <;> by_cases hb : a = 255 <;> simp [ha,hb] <;>
          intro h <;> cases h
      | nil =>
        by_cases zero : a = 0
        · subst a
          exact iff_of_false (by intro h; cases h) (by decide)
        by_cases ff : a = 255
        · subst a
          exact iff_of_true rfl rfl
        simp [zero,ff]
  · have ne : (v.tag == 1) = false := by simpa using tag
    simp only [bne,ne,Bool.not_false,if_true,tag,false_and,iff_false]
    intro h; cases h

def parts : List Der.Value → Option Extension
  | [o,d] =>
    if oidOK o ∧ d.tag = 4 then some ⟨o.content,false,d.content⟩ else none
  | [o,c,d] =>
    if oidOK o ∧ criticalOK c ∧ d.tag = 4 then some ⟨o.content,true,d.content⟩ else none
  | _ => none

private def decodeParts (xs : List Der.Value) : Except TlsCertError Extension := do
  match xs with
  | [o,d] =>
    EthLib.Base.ensure (d.tag = 4) .certificate
    return ⟨← der (Der.oid o), false, d.content⟩
  | [o,c,d] =>
    EthLib.Base.ensure (d.tag = 4) .certificate
    let b ← der (Der.boolean c)
    EthLib.Base.ensure (b = true) .certificate
    return ⟨← der (Der.oid o), b, d.content⟩
  | _ => throw .certificate

private theorem finish_oid (o d : Der.Value) (b : Bool) :
    (do return (⟨← der (Der.oid o), b, d.content⟩ : Extension)).toOption =
      if oidOK o then some ⟨o.content,b,d.content⟩ else none := by
  have spec := oid_eq o
  cases e : Der.oid o <;> rw [e] at spec
  · split at spec
    · contradiction
    · rename_i h; rw [if_neg h]; rfl
  · split at spec
    · rename_i h; rw [if_pos h]; cases spec; rfl
    · contradiction

private theorem parts_eq (xs : List Der.Value) : (decodeParts xs).toOption = parts xs := by
  match xs with
  | [] | [_] | _ :: _ :: _ :: _ :: _ => rfl
  | [o,d] =>
    by_cases tag : d.tag = 4
    · simp only [decodeParts,EthLib.Base.ensure,tag,if_true,parts,and_true]
      exact finish_oid o d false
    · simp only [decodeParts,EthLib.Base.ensure,tag,if_false,parts,and_false]
      rfl
  | [o,c,d] =>
    by_cases tag : d.tag = 4
    · simp only [decodeParts,EthLib.Base.ensure,tag,if_true,parts]
      by_cases crit : criticalOK c
      · rw [(critical_iff c).mpr crit]
        simp only [crit,and_true]
        exact finish_oid o d true
      · rw [if_neg (fun h => crit h.2.1)]
        cases e : Der.boolean c with
        | error => rfl
        | ok b =>
          cases b
          · rfl
          · exact False.elim (crit ((critical_iff c).mp e))
    · simp only [decodeParts,EthLib.Base.ensure,tag,if_false,parts,and_false]
      rfl

theorem extension_eq (v : Der.Value) :
    (readExtension v).toOption =
      if v.tag = 0x30 then (siblings v.content 0).bind parts else none := by
  by_cases t : v.tag = 0x30
  · rw [if_pos t, ← fields_eq v t]
    unfold readExtension
    cases fields 0x30 v with
    | error => rfl
    | ok xs => exact parts_eq xs
  · rw [if_neg t]
    unfold readExtension fields
    simp only [EthLib.Base.ensure,t,if_false]
    rfl

end Quic.CertExts
