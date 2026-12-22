import Proofs.QuicKeyUpdateFinish
import Proofs.QuicMaybeKeyUpdateRISCV64Branch

noncomputable section
namespace Quic.MaybeKeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.MaybeKeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

variable {next v : Address} {i j n : Nat}

theorem outside (e : Entry p base s perm) (ok : writeAt s a n) (d : BitVec (8*n))
    (sep : ∀ i < n, b ≠ offset a i) :
    (view p (store p t next a n d)).byteAt b = (view p t).byteAt b := by
  apply congrArg (fun z : Option (BitVec 8) => z.getD 0)
  apply patch_outside (stage t next) (p.physical a) n d
  intro i hi same
  apply sep i hi
  symm
  apply e.unique a b n ok i hi
  rw [e.contiguous a n ok i hi]
  exact BitVec.eq_of_toNat_eq same.symm

theorem storedByte (t : RAMMachine) (p : Placement) (next a : Address) (d : BitVec 8) :
    (view p (store p t next a 1 d)).byteAt a = d := by
  change ((patchRAM (stage t next) (p.physical a + 0) ((d >>> 0).setWidth 8)).mem[
    (p.physical a).toNat]?).getD 0 = d
  simp [patchRAM_at]

theorem storedWord (e : Entry p base s perm) (ok : writeAt s a 8) (v : Address) :
    mappedBytes (view p (store p t next a 8 v)) a 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit bitFits
  have byteFits : bit / 8 < 8 := by omega
  have inside : bit % 8 < 8 := Nat.mod_lt _ (by decide)
  have bitSplit : 8 * (bit / 8) + bit % 8 = bit := by omega
  have octet := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (mapped_octet (view p (store p t next a 8 v)) a (bit / 8) byteFits)
  dsimp only at octet
  rw [BitVec.getLsbD_extractLsb'] at octet
  simp only [inside, decide_true, Bool.true_and, bitSplit] at octet
  rw [octet]
  change (((patchWord (stage t next) (p.physical a) v).mem[
    (p.physical (offset a (bit / 8))).toNat]?).getD 0).getLsbD _ = _
  rw [e.contiguous a 8 ok _ byteFits,offset,patchWord_byte _ _ _ _ byteFits]
  simp [BitVec.getLsbD_ushiftRight, inside, bitSplit]

def slot (s : RAMMachine) (i : Nat) := offset (stack s) (8 * i)

theorem stackNat (e : Entry p base s perm) :
    (stack s).toNat = (stackPointer s).toNat - 112 := by
  have := e.lower
  rw [stack,BitVec.toNat_sub]
  simp; omega

theorem slotAligned (e : Entry p base s perm) (hi : i < 13) :
    (slot s i).toNat % 8 = 0 := by
  have := e.spAligned
  have low := e.lower
  have sn := stackNat e
  rw [slot,offset,offset_nat _ _ (by omega)]
  omega

theorem slotGrant (s : RAMMachine) (hi : i < 13) : writeAt s (slot s i) 8 :=
  ⟨rfl,i,by omega,rfl⟩

theorem slotOwn (p : Placement) (s : RAMMachine) (hi : i < 13) (hj : j < 8) :
    outer p s (p.physical (offset (slot s i) j)).toNat := by
  refine ⟨8 * i+j,by omega,?_⟩
  simp only [slot,offset,BitVec.ofNat_add,BitVec.add_assoc]

theorem slotOther (e : Entry p base s perm) (hi : i < 13) (hj : j < 13) (ne : i ≠ j) :
    mappedBytes (view p (store p t next (slot s i) 8 v)) (slot s j) 8 =
      mappedBytes (view p t) (slot s j) 8 := by
  apply mapped_agrees
  intro k hk
  apply outside e (slotGrant s hi)
  intro l hl eq
  change offset (stack s) (8 * j) + BitVec.ofNat 64 k =
    offset (stack s) (8 * i) + BitVec.ofNat 64 l at eq
  rw [addOffset,addOffset] at eq
  have := offsetInj (by omega) (by omega) eq
  omega

def Slots (p : Placement) (s t : RAMMachine) (n : Nat := 13) :=
  ∀ i < n, mappedBytes (view p t) (slot s i) 8 = snapshot s i

theorem Slots.save (e : Entry p base s perm) (h : Slots p s t n) (hn : n ≤ i) (hi : i < 13) :
    Slots p s (store p t next (slot s i) 8 v) n := by
  intro j hj
  rw [slotOther e hi (by omega) (by omega)]
  exact h j hj

theorem Slots.push (e : Entry p base s perm) (h : Slots p s t i) (hi : i < 13) :
    Slots p s (store p t next (slot s i) 8 (snapshot s i)) (i+1) := by
  intro j hj
  by_cases hit : j = i
  · subst j; exact storedWord e (slotGrant s (by omega)) _
  exact Slots.save e h (Nat.le_refl i) (by omega) j (by omega)

end Quic.MaybeKeyUpdate.RISCV64
