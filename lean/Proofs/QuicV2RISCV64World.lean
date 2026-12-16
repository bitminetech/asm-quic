import Proofs.RISCV64ResidentWord
import Expected.QuicV2RISCV64World
import Proofs.QuicV2RISCV64SaveChain
import Proofs.QuicV2RISCV64Restore

noncomputable section
namespace Quic.V2.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress wireBytes)
open Quic.Put24.Contract (Load)
open Registered (Public)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}

private theorem mappedBit (m : LinuxMapping) (p : Address) (n byte i : Nat)
    (within : byte < n) (bit : i < 8) :
    (mappedBytes m p n).getLsbD (8 * byte + i) = (m.byteAt (p + BitVec.ofNat 64 byte)).getLsbD i := by
  induction n generalizing p byte with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have first : byte = 0 := by omega
      subst byte
      simp [mappedBytes]
    | succ n =>
      change (mappedBytes m (p + 1#64) (n + 1) ++ m.byteAt p).getLsbD (8 * byte + i) = _
      rw [BitVec.getLsbD_append]
      cases byte with
      | zero => simp [bit]
      | succ byte =>
        have above : ¬8 * (byte + 1) + i < 8 := by omega
        have left : 8 * (byte + 1) + i - 8 = 8 * byte + i := by omega
        simp only [above, if_false, left]
        rw [ih _ _ (by omega), BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, Nat.add_comm 1 byte]

theorem mappedWord (m : LinuxMapping) (p value : Address)
    (bytes : ∀ j < 8, m.byteAt (p + BitVec.ofNat 64 j) = (value >>> (8 * j)).setWidth 8) :
    mappedBytes m p 8 = value := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have idx : 8 * (i / 8) + i % 8 = i := by omega
  have byte : i / 8 < 8 := by omega
  have bit : i % 8 < 8 := by omega
  conv => lhs; rw [← idx, mappedBit m p 8 _ _ byte bit]
  rw [bytes _ byte]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, bit, decide_true, Bool.true_and]
  rw [idx]



theorem along (p : Address) (i j : Nat) :
    relativeAddress (relativeAddress p i) j = relativeAddress p (i+j) := by
  simp only [relativeAddress,BitVec.add_assoc,BitVec.ofNat_add]

theorem offNat (p : Address) (i : Nat) (h : p.toNat + i < 2^64) :
    (relativeAddress p i).toNat = p.toNat + i := by
  simp only [relativeAddress,BitVec.toNat_add,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt h]

theorem Grants.stackBound (h : Grants g) : g.fp.toNat + 160 ≤ 2^64 :=
  h.owned.stack
theorem Grants.outBound (h : Grants g) : g.out.toNat + 24 ≤ 2^64 :=
  h.owned.output
theorem Grants.slotNat (h : Grants g) {i : Nat} (hi : i < 160) :
    (slot g i).toNat = g.fp.toNat + i :=
  offNat _ _ (by have := h.stackBound; omega)
theorem Grants.align (h : Grants g) {i : Nat} (hi : i < 20) :
    (slot g (8 * i)).toNat % 8 = 0 := by
  rw [h.slotNat (by omega)]
  have := h.aligned
  omega

theorem Grants.stackNe (h : Grants g) {i j : Nat} (hi : i < 160) (hj : j < 160) (ne : i ≠ j) :
    (g.phys (slot g i)).toNat ≠ (g.phys (slot g j)).toNat := by
  intro eq
  have e := h.unique _ _ (.inl ⟨i,hi,rfl⟩) (.inl ⟨j,hj,rfl⟩) (BitVec.eq_of_toNat_eq eq)
  have := congrArg BitVec.toNat e
  rw [h.slotNat hi,h.slotNat hj] at this
  omega

theorem Grants.disjoint (h : Grants g) {i j : Nat} (hi : i < 160) (hj : j < 24) :
    (g.phys (slot g i)).toNat ≠ (g.phys (outAt g j)).toNat := by
  intro eq
  have e := h.unique _ _ (.inl ⟨i,hi,rfl⟩) (.inr ⟨j,hj,rfl⟩) (BitVec.eq_of_toNat_eq eq)
  apply h.owned.separate (slot g i)
  · change g.fp.toNat ≤ _ ∧ _ < g.fp.toNat + 160
    rw [h.slotNat hi]
    omega
  · rw [e]
    change g.out.toNat ≤ _ ∧ _ < g.out.toNat + 24
    unfold outAt
    rw [offNat _ _ (by have := h.outBound; omega)]
    omega

theorem Grants.contig (h : Grants g) {i j : Nat} (hi : i < 20) (hj : j < 8) :
    g.phys (slot g (8 * i+j)) = relativeAddress (savePhys g i) j := by
  unfold slot
  rw [← along]
  exact h.linear _ (.inl ⟨i,hi,rfl⟩) j hj

theorem Frame.set (f : Frame g m) (r : Register) (v : RegisterType r) (ok : changed r) :
    Frame g (put m r v) := by
  refine ⟨fun a ha => ?_,f.ram,f.retains⟩
  rw [read_put_other _ _ _ _ (by intro e; subst a; contradiction),f.regs a ha]

theorem Frame.transfer (f : Frame g m) (regs : ∀ r, ¬ changed r → t.regs.get? r = m.regs.get? r)
    (mem : ∀ i, Outside g 24 i → t.mem[i]? = m.mem[i]?) (keep : RetainsRAM m t) : Frame g t :=
  ⟨fun r h => (regs r h).trans (f.regs r h),(fun i h => (mem i h).trans (f.ram i h)),f.retains.trans keep⟩

theorem Frame.readOnly (f : Frame g m) (h : Grants g) {r : Baseline.Region}
    (hr : r ∈ Registered.inputRegions g.key) {j : Nat} (hj : j < r.size) :
    g.read m (relativeAddress r.base j) = g.read g.s (relativeAddress r.base j) := by
  unfold Guest.read
  rw [f.ram _ (h.immutable r hr _ hj)]

theorem Frame.input (f : Frame g m) (h : Grants g) {j : Nat} (hj : j < g.n.toNat) :
    g.read m (relativeAddress g.wire j) = g.read g.s (relativeAddress g.wire j) :=
  f.readOnly h (r := ⟨g.wire,g.n.toNat⟩) (by exact .tail _ (.head _)) hj

theorem wordSame {p : Address} (eq : ∀ j < 8, g.read m (relativeAddress p j) = g.read t (relativeAddress p j)) :
    g.word m p = g.word t p := by
  unfold Guest.word
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have idx : 8 * (i / 8) + i % 8 = i := by omega
  have byte : i / 8 < 8 := by omega
  have bit : i % 8 < 8 := by omega
  rw [← idx,mappedBit _ _ 8 _ _ byte bit,mappedBit _ _ 8 _ _ byte bit]
  exact congrArg (fun b : BitVec 8 => b.getLsbD (i%8)) (eq _ byte)

theorem Frame.count (f : Frame g m) (h : Grants g) : g.word m g.count = g.n :=
  wordSame (fun j hj => f.readOnly h (r := ⟨g.count,8⟩) (.head _) hj)

def store (g : Guest) (m : RAMMachine) (i : Nat) (v : Address) := patchWord m (savePhys g i) v

theorem storeSame (h : Grants g) {i j : Nat} (hi : i < 20) (hj : j < 160)
    (apart : j < 8 * i ∨ 8 * i+8 ≤ j) (v : Address) :
    g.read (store g m i v) (slot g j) = g.read m (slot g j) := by
  unfold Guest.read store
  rw [patchWord_outside]
  intro k hk
  rw [← show g.phys (slot g (8 * i+k)) = savePhys g i + BitVec.ofNat 64 k from h.contig hi hk]
  exact h.stackNe hj (by omega) (by omega)

theorem storeOther (h : Grants g) {i j : Nat} (hi : i < 20) (hj : j < 20) (apart : i ≠ j) (v : Address) :
    g.word (store g m i v) (slot g (8*j)) = g.word m (slot g (8*j)) := by
  apply wordSame
  intro k hk
  unfold slot
  rw [along]
  exact storeSame h hi (j := 8*j+k) (by omega) (by omega) v

theorem storeAt (h : Grants g) {i : Nat} (hi : i < 20) (v : Address) :
    g.word (store g m i v) (slot g (8 * i)) = v := by
  apply mappedWord
  intro j hj
  change g.read _ (relativeAddress (relativeAddress g.fp (8 * i)) j) = _
  rw [along]
  unfold Guest.read store
  rw [show g.phys (relativeAddress g.fp (8 * i+j)) = savePhys g i + BitVec.ofNat 64 j from h.contig hi hj]
  exact congrArg (fun b : Option (BitVec 8) => b.getD 0) (patchWord_byte m _ v j hj)

theorem MemoryFrame.write {n i : Nat} (f : MemoryFrame g m n) (h : Grants g) (hi : i < 20) (v : Address) :
    MemoryFrame g (store g m i v) n := by
  intro k hk
  unfold store
  rw [patchWord_outside, f _ hk]
  intro j hj
  rw [← show g.phys (slot g (8 * i+j)) = savePhys g i + BitVec.ofNat 64 j from h.contig hi hj]
  exact hk.1 _ (by omega)

theorem Frame.write (f : Frame g m) (h : Grants g) {i : Nat} (hi : i < 20) (v : Address) :
    Frame g (store g m i v) := by
  refine ⟨fun r hr => ?_,f.ram.write h hi v,f.retains.trans (.patchWordRAM m (savePhys g i) v)⟩
  unfold store
  rw [wordRegs,f.regs r hr]

end Quic.V2.RISCV64
