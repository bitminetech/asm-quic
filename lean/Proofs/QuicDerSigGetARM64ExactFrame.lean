import Proofs.QuicDerSigGetARM64Resume


set_option maxRecDepth 10000

namespace Quic.DerSigGet.ARM64

open Arm64
open Quic.Baseline (Address)
open Quic.DerIntGet (address region)
open Quic.DerIntGet.ARM64 (ByteFrame nextMem writtenMem)

theorem exactIntegerFrame {profile : Quic.Put24.Contract.Profile} {q : Quic.DerIntGet.Public}
    {input : Nat} (g : Quic.DerIntGet.Geometry profile 256 q ⟨input, 8, 32⟩) {m t : Memory}
    (final : t = Quic.DerIntGet.ARM64.finalMem q m) :
    ByteFrame (Quic.DerIntGet.Published q) m t := by
  have nextFrame (value : Address) : ByteFrame (region q.next 8).Contains m (nextMem q m value) :=
    ByteFrame.word (fun i hi => Quic.DerIntGet.contains_of_index _ g.nextValid hi)
  have written (n : Nat) (fit : n ≤ 32) :
      ByteFrame (fun a => (region q.next 8).Contains a ∨ (region q.magnitude 32).Contains a)
        m (writtenMem q m n) := by
    induction n with
    | zero => exact (nextFrame _).mono (fun _ => Or.inl)
    | succ n ih =>
      have before := ih (by omega)
      exact before.trans (ByteFrame.byte (Or.inr
        (Quic.DerIntGet.contains_of_index _ g.magnitudeValid (by omega : n < 32))))
  have agrees := Quic.DerIntGet.result_plan q g.captured
  cases path : Quic.DerIntGet.path q with
  | needNext | needMagnitude =>
    simp [Quic.DerIntGet.ARM64.finalMem, path] at final
    rw [final]
    exact ByteFrame.refl _
  | accepted sign =>
    simp only [Quic.DerIntGet.ARM64.finalMem, path] at final
    rw [final]
    apply (written 32 (by decide)).mono
    intro a ha
    simpa [Quic.DerIntGet.Published, agrees, Quic.DerIntGet.plannedResult, path] using ha
  | _ =>
    simp only [Quic.DerIntGet.ARM64.finalMem, path] at final
    rw [final]
    apply (nextFrame 0).mono
    intro a ha
    simpa [Quic.DerIntGet.Published, agrees, Quic.DerIntGet.plannedResult, path] using ha

def PublicationWrites (p : Public) (a : Address) : Prop :=
  p.stackWritable.Contains a ∨ (region p.found 8).Contains a ∨
    ((read p.bytes).r.isSome ∧ (region p.signature 32).Contains a) ∨
    ((read p.bytes).s.isSome ∧ (region (address p.signature 32) 32).Contains a)

open Quic.Put24.Contract (Load)

theorem exactScalarFrame {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {start slot resume : Nat} {m t : Memory}
    (enough : 64 ≤ (key (os := os) l g.state).signatureCapacity)
    (which : slot = 0 ∨ slot = 32) (resumeOK : resume = 120 ∨ resume = 156)
    (final : let p := key (os := os) l g.state
      t = Quic.DerIntGet.ARM64.finalMem (integerPublic p (address p.entry resume) start slot) m)
    (scalar : ∀ v, (Quic.DerIntGet.reference (key (os := os) l g.state).bytes
      (key (os := os) l g.state).count start 8 32).2 = some v → v.magnitude.isSome →
      if slot = 0 then (read (key (os := os) l g.state).bytes).r.isSome
      else (read (key (os := os) l g.state).bytes).s.isSome) :
    ByteFrame (PublicationWrites (key (os := os) l g.state)) m t := by
  let p := key (os := os) l g.state
  let f := p.sp - 80
  let q := integerPublic p (address p.entry resume) start slot
  have geom : Geometry os.profile 212 256 p g.extents := h.geometry
  have callee := integerGeometry (start := start) geom h.stackAligned enough which resumeOK rfl
  have exactBytes := exactIntegerFrame callee final
  have size : os.profile.stack = 0 := by cases os <;> rfl
  have valid : (region f 80).Valid := by
    simpa [f, Public.stack, size] using h.geometry.valid (p.stack os.profile) (by simp [p])
  apply exactBytes.mono
  intro a wrote
  unfold Quic.DerIntGet.Published at wrote
  cases out : (Quic.DerIntGet.result q).2 with
  | none =>
    change (match (Quic.DerIntGet.result q).2 with | none => False | some _ => _) at wrote
    rw [out] at wrote
    contradiction
  | some v =>
    change (match (Quic.DerIntGet.result q).2 with | none => False | some _ => _) at wrote
    rw [out] at wrote
    rcases wrote with next | ⟨magn, hit⟩
    · apply Or.inl
      have offset := Quic.DerIntGet.add_toNat f valid (by decide : 48 < 80)
      change (address f 48).toNat ≤ a.toNat ∧ a.toNat < (address f 48).toNat + 8 at next
      change f.toNat ≤ a.toNat ∧ a.toNat < f.toNat + 80
      omega
    · obtain rfl | rfl := which
      · have selected := scalar v out magn
        change (read p.bytes).r.isSome = true at selected
        exact Or.inr (Or.inr (Or.inl ⟨selected, by
          change (region (address p.signature 0) 32).Contains a at hit
          simpa only [Quic.DerIntGet.address_zero] using hit⟩))
      · have selected := scalar v out magn
        change (read p.bytes).s.isSome = true at selected
        exact Or.inr (Or.inr (Or.inr ⟨selected, hit⟩))

end Quic.DerSigGet.ARM64
