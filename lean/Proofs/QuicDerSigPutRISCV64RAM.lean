import Proofs.QuicDerSigPutRISCV64State

set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

noncomputable section

namespace Quic.DerSigPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.DerIntPut (Access address address_add address_nat address_next address_zero contains_address region)
open Quic.DerIntPut.RISCV64 (Guest r reg view liveByte advance byteStore wordStore mappedWordAgrees)

def ByteFrame (g : Guest) (allowed : Address → Prop) (s t : RAMMachine) : Prop :=
  ∀ a, ¬ allowed a → liveByte g t a = liveByte g s a

theorem ByteFrame.trans {g allowed s t u} (h : ByteFrame g allowed s t) (k : ByteFrame g allowed t u) :
    ByteFrame g allowed s u := fun a ha => (k a ha).trans (h a ha)

theorem ByteFrame.weaken {g s t} {a b : Address → Prop} (h : ByteFrame g a s t)
    (subset : ∀ x, a x → b x) : ByteFrame g b s t :=
  fun x outside => h x (fun inside => outside (subset x inside))

theorem ByteFrame.word {g s t} {f : Address → Prop} (h : ByteFrame g f s t) (a : Address)
    (outside : ∀ i < 8, ¬ f (address a i)) :
    mappedBytes (view g t) a 8 = mappedBytes (view g s) a 8 :=
  mappedWordAgrees g s t a 8 (fun i hi => h _ (outside i hi))

theorem readByteWrite {l s} (h : Loaded l s) (m : RAMMachine) (a q : Address) (v : BitVec 8)
    (out : Writable (key l s) a) :
    liveByte s (patchRAM m (s.physicalAt a) v) q = if q = a then v else liveByte s m q := by
  by_cases same : q = a
  · subst q
    rw [if_pos rfl]
    unfold liveByte
    rw [patchRAM_at]
    rfl
  · rw [if_neg same]
    unfold liveByte
    rw [patchRAM_outside]
    intro eq
    exact same (h.writableNoSynonym a out q (BitVec.eq_of_toNat_eq eq.symm)).symm

theorem patchWordFrame {l g} (h : Loaded l g) (m : RAMMachine) (a v : Address)
    (physMap : ∀ i < 8, g.physicalAt (address a i) = address (g.physicalAt a) i)
    (allowed : ∀ i < 8, Writable (key l g) (address a i))
    (valid : (region a 8).Valid) :
    ByteFrame g (region a 8).Contains m (patchWord m (g.physicalAt a) v) := by
  intro q outside
  unfold liveByte
  rw [patchWord_outside]
  intro i hi eq
  have pt : g.physicalAt q = g.physicalAt (address a i) := by
    rw [physMap i hi]
    exact BitVec.eq_of_toNat_eq eq
  exact outside ((h.writableNoSynonym _ (allowed i hi) q pt.symm).symm ▸ contains_address valid hi)

theorem stackPatch {l g} (h : Loaded l g) (m : RAMMachine) (i : Nat) (hi : i < 6) (v : Address) :
    let a := address ((key l g).stackBase .linuxRV) (8 * i)
    ByteFrame g (region a 8).Contains m (patchWord m (g.physicalAt a) v) := by
  dsimp only
  exact patchWordFrame h m _ v (h.physicalWord _ (.inr ⟨i, hi, rfl⟩))
    (fun j hj => .inr (.inr (stackWordByte h i hi j hj)))
    (regionSub h.geometry.stackValid (show 8 * i < 48 by omega) (show 8 * i + 8 ≤ 48 by omega))

theorem stackKeepsWord {l g} (h : Loaded l g) (m : RAMMachine) (i j : Nat)
    (hi : i < 6) (hj : j < 6) (apart : i ≠ j) (v : Address) :
    let w := address ((key l g).stackBase .linuxRV) (8 * i)
    let a := address ((key l g).stackBase .linuxRV) (8 * j)
    mappedBytes (view g (patchWord m (g.physicalAt w) v)) a 8 = mappedBytes (view g m) a 8 := by
  dsimp only
  let b := (key l g).stackBase .linuxRV
  have valid : (region b 48).Valid := h.geometry.stackValid
  apply ByteFrame.word (stackPatch h m i hi v)
  intro k hk hq
  rw [address_add] at hq
  change (address b (8 * i)).toNat ≤ (address b (8 * j+k)).toNat ∧
    (address b (8 * j+k)).toNat < (address b (8 * i)).toNat + 8 at hq
  rw [address_nat valid (show 8 * i < 48 by omega), address_nat valid (show 8 * j+k < 48 by omega)] at hq
  omega

theorem wordReadBack (s : Guest) (m : RAMMachine) (a v : Address)
    (physMap : ∀ i < 8, s.physicalAt (address a i) = address (s.physicalAt a) i) :
    mappedBytes (view s (patchWord m (s.physicalAt a) v)) a 8 = v := by
  let t := patchWord m (s.physicalAt a) v
  have read (i : Nat) (hi : i < 8) :
      liveByte s t (address a i) = (v >>> (8 * i)).setWidth 8 := by
    unfold liveByte
    have phys : s.physicalAt (address a i) = address (s.physicalAt a) i := physMap i hi
    rw [phys]
    exact congrArg (fun o => Option.getD o 0) (patchWord_byte m _ v i hi)
  change mappedBytes (view s t) a 8 = v
  conv => lhs; arg 2; rw [← address_zero a]
  simp only [mappedBytes, view, address_next]
  rw [read 0 (by decide), read 1 (by decide), read 2 (by decide), read 3 (by decide),
    read 4 (by decide), read 5 (by decide), read 6 (by decide), read 7 (by decide)]
  simp only [BitVec.setWidth_ushiftRight_eq_extractLsb]
  repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  simp

end Quic.DerSigPut.RISCV64
