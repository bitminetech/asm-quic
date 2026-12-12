import Proofs.QuicAssignIDsRISCV64Setup

noncomputable section
namespace Quic.AssignIDs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

theorem mappedBytes_eq {f g : LinuxMapping} (a : Baseline.Address) (n : Nat)
    (same : ∀ j < n, f.byteAt (address a j) = g.byteAt (address a j)) :
    mappedBytes f a n = mappedBytes g a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simpa [mappedBytes, address] using same 0 (by decide)
    | succ n =>
      simp only [mappedBytes]
      have lower : f.byteAt a = g.byteAt a := by simpa [address] using same 0 (by omega)
      rw [lower, ih (a+1#64)]
      intro j hj
      have eq : address (a+1#64) j = address a (j+1) := by
        unfold address
        rw [BitVec.ofNat_add]
        change a + 1 + BitVec.ofNat 64 j = a + (BitVec.ofNat 64 j + 1)
        bv_omega
      rw [eq]
      exact same (j+1) (by omega)

theorem mappedBytes_of_word (f : LinuxMapping) (a : Baseline.Address) (v : Word)
    (bytes : ∀ j < 8, f.byteAt (address a j) = (v >>> (8 * j)).setWidth 8) :
    mappedBytes f a 8 = v := by
  have data (j : Nat) (h : j < 8) :
      f.byteAt (a + BitVec.ofNat 64 j) = v.extractLsb' (8*j) 8 := by
    rw [← BitVec.setWidth_ushiftRight_eq_extractLsb]
    exact bytes j h
  change mappedBytes f a 8 = v
  simp only [mappedBytes, BitVec.add_assoc]
  have a0 : f.byteAt a = v.extractLsb' 0 8 := by simpa using data 0 (by decide)
  have a1 : f.byteAt (a+1#64) = v.extractLsb' 8 8 := data 1 (by decide)
  have a2 : f.byteAt (a+2#64) = v.extractLsb' 16 8 := data 2 (by decide)
  have a3 : f.byteAt (a+3#64) = v.extractLsb' 24 8 := data 3 (by decide)
  have a4 : f.byteAt (a+4#64) = v.extractLsb' 32 8 := data 4 (by decide)
  have a5 : f.byteAt (a+5#64) = v.extractLsb' 40 8 := data 5 (by decide)
  have a6 : f.byteAt (a+6#64) = v.extractLsb' 48 8 := data 6 (by decide)
  have a7 : f.byteAt (a+7#64) = v.extractLsb' 56 8 := data 7 (by decide)
  simp only [show 1#64 + 1#64 = 2#64 by decide, show 1#64 + 2#64 = 3#64 by decide,
    show 1#64 + 3#64 = 4#64 by decide, show 1#64 + 4#64 = 5#64 by decide,
    show 1#64 + 5#64 = 6#64 by decide, show 1#64 + 6#64 = 7#64 by decide,
    a0, a1, a2, a3, a4, a5, a6, a7]
  bv_normalize

def liveWord (s : Guest) (m : RAMMachine) (p : Baseline.Address) : Word :=
  mappedBytes (liveMapping s m) p 8

theorem liveWord_mem {s : Guest} {m n : RAMMachine} (h : m.mem = n.mem) (p : Baseline.Address) :
    liveWord s m p = liveWord s n p := by
  unfold liveWord
  apply mappedBytes_eq
  intro j hj
  change (m.mem[_]?).getD 0 = (n.mem[_]?).getD 0
  rw [h]

theorem liveWord_after_other {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    (m : RAMMachine) (p v a : Word) (which : p ∈ writeAddresses (key l s))
    (out : ∀ j < 8, ∀ k < 8, address a j ≠ address p k) :
    liveWord s (patchWord m (s.physicalAt p) v) a = liveWord s m a := by
  unfold liveWord
  apply mappedBytes_eq
  intro j hj
  change ((patchWord m (s.physicalAt p) v).mem[_]?).getD 0 = (m.mem[_]?).getD 0
  apply congrArg (fun x : Option (BitVec 8) => x.getD 0)
  apply patchWord_outside
  intro k hk eq
  exact out j hj k hk (e.writableNoSynonym p which (address a j) k hk (BitVec.eq_of_toNat_eq eq))

theorem liveWord_after_same {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    (m : RAMMachine) (p v : Word) (which : p ∈ writeAddresses (key l s)) :
    liveWord s (patchWord m (s.physicalAt p) v) p = v := by
  apply mappedBytes_of_word
  intro j hj
  change ((patchWord m (s.physicalAt p) v).mem[(s.physicalAt (address p j)).toNat]?).getD 0 = _
  rw [e.physicalWrite p which j hj]
  have eq := patchWord_byte m (s.physicalAt p) v j hj
  change ((patchWord m (s.physicalAt p) v).mem[(s.physicalAt p + BitVec.ofNat 64 j).toNat]?).getD 0 = _
  rw [eq]
  rfl

end Quic.AssignIDs.RISCV64
