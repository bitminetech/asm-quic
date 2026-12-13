import Proofs.QuicDerSigGetARM64FirstCall

namespace Quic.DerSigGet.ARM64

open Arm64
open Quic.Baseline (Address)
open Quic.DerIntGet (address address_add region)
open Quic.DerIntGet.ARM64 (ByteFrame)
open Quic.Put24.Contract (Load)

theorem integerPostFrame {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {m t : Memory} {start slot : Nat} {ret : Address}
    (enough : 64 ≤ (key (os := os) l g.state).signatureCapacity)
    (slotAllowed : slot = 0 ∨ slot = 32)
    (before : ByteFrame (LocalWrites (key (os := os) l g.state) g.extents) g.state.mem m)
    (after : let q := integerPublic (key (os := os) l g.state) ret start slot
      ByteFrame (fun a => (region q.next 8).Contains a ∨ (region q.magnitude 32).Contains a) m t) :
    ByteFrame (LocalWrites (key (os := os) l g.state) g.extents) g.state.mem t := by
  let p := key (os := os) l g.state
  let f := p.sp - 80
  have stackSize : os.profile.stack = 0 := by cases os <;> rfl
  have validStack : (region f 80).Valid := by
    simpa [f, Public.stack, stackSize] using h.geometry.valid (p.stack os.profile) (by simp [p])
  have validSig : (region p.signature g.extents.signature).Valid := h.geometry.valid _ (by simp [p])
  have bounds : slot + 32 ≤ g.extents.signature := by
    have cap := Nat.le_trans enough h.geometry.declared.2.2
    rcases slotAllowed with rfl | rfl <;> omega
  apply before.trans (after.mono ?_)
  intro a hit
  rcases hit with hn | hs
  · apply Or.inl
    have offset := Quic.DerIntGet.add_toNat f validStack (by decide : 48 < 80)
    change (address f 48).toNat ≤ a.toNat ∧ a.toNat < (address f 48).toNat + 8 at hn
    change f.toNat ≤ a.toNat ∧ a.toNat < f.toNat + 80
    omega
  · apply Or.inr
    have offset := Quic.DerIntGet.add_toNat p.signature validSig (by omega : slot < g.extents.signature)
    change (address p.signature slot).toNat ≤ a.toNat ∧ a.toNat < (address p.signature slot).toNat + 32 at hs
    change p.signature.toNat ≤ a.toNat ∧ a.toNat < p.signature.toNat + g.extents.signature
    omega

theorem integerAvoidsStackWord {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {start slot : Nat} {ret : Address}
    (enough : 64 ≤ (key (os := os) l g.state).signatureCapacity)
    (slotAllowed : slot = 0 ∨ slot = 32)
    (off i : Nat) (fits : off + 8 ≤ 80) (beside : off + 8 ≤ 48 ∨ 56 ≤ off) (small : i < 8) :
    let p := key (os := os) l g.state
    let q := integerPublic p ret start slot
    let a := address (address (p.sp - 80) off) i
    ¬((region q.next 8).Contains a ∨ (region q.magnitude 32).Contains a) := by
  let p := key (os := os) l g.state
  let f := p.sp - 80
  have size : os.profile.stack = 0 := by cases os <;> rfl
  have stack : p.stack os.profile = region f 80 := by simp [f, Public.stack, size]
  have valid : (region f 80).Valid := stack ▸ h.geometry.valid (p.stack os.profile) (by simp [p])
  let a := address f (off+i)
  have addr : (address (address f off) i) = a := address_add _ _ _
  have within : (region f 80).Contains a := Quic.DerIntGet.contains_of_index _ valid (by omega)
  have below := Quic.DerIntGet.add_toNat f valid (by omega : off+i < 80)
  have next := Quic.DerIntGet.add_toNat f valid (by decide : 48 < 80)
  change ¬((region (address f 48) 8).Contains (address (address f off) i) ∨
    (region (address p.signature slot) 32).Contains (address (address f off) i))
  intro hp
  rw [addr] at hp
  rcases hp with hn | hs
  · change (address f 48).toNat ≤ a.toNat ∧ a.toNat < (address f 48).toNat + 8 at hn
    change a.toNat = f.toNat + (off+i) at below
    omega
  · have extent := Nat.le_trans enough h.geometry.declared.2.2
    have cap : slot + 32 ≤ g.extents.signature := by
      rcases slotAllowed with rfl | rfl <;> omega
    have validSig : (region p.signature g.extents.signature).Valid := h.geometry.valid _ (by simp [p])
    have offset := Quic.DerIntGet.add_toNat p.signature validSig (by omega : slot < g.extents.signature)
    change (address p.signature slot).toNat ≤ a.toNat ∧
      a.toNat < (address p.signature slot).toNat + 32 at hs
    have out : (region p.signature g.extents.signature).Contains a := by
      change p.signature.toNat ≤ a.toNat ∧ a.toNat < p.signature.toNat + g.extents.signature
      omega
    exact h.geometry.writableDisjoint.2.2 _ out (stack.symm ▸ within)

theorem integerFinalReadable (q : Quic.DerIntGet.Public) (m : Memory) (a : Address) (n : Nat)
    (read : m.canRead a n = true) :
    (Quic.DerIntGet.ARM64.finalMem q m).canRead a n = true := by
  have written (length : Nat) : (Quic.DerIntGet.ARM64.writtenMem q m length).canRead a n = true := by
    induction length with
    | zero => exact writeWordReadable m _ _ read
    | succ length ih => exact writeByteReadable _ _ _ ih
  unfold Quic.DerIntGet.ARM64.finalMem
  split
  case h_1 => exact read
  case h_2 => exact read
  case h_3 => exact written 32
  case h_4 => exact writeWordReadable m _ _ read

end Quic.DerSigGet.ARM64
