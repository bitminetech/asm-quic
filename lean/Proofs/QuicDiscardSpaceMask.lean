import Proofs.QuicDiscardSpaceSelector
namespace Quic.DiscardSpace.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.HeapFree.Registered (inside)

set_option maxRecDepth 30000
set_option maxHeartbeats 1900000

variable {p : Buffers} {mem : Bytes} {pr : Profile}


theorem drop_zero {v : Address} {d : Nat} (f : Field p (v + BitVec.ofNat 64 0) (d+0)) :
    Field p v d := by
  rw [show v + BitVec.ofNat 64 0 = v by bv_omega,Nat.add_zero] at f
  exact f

theorem discard_mask (m : Bytes) (q : DropSpaceRecords.Request) :
    (RangesAdd.readWord m (space q) &&& 4 != 0) = discarded m q := by
  let v := RangesAdd.readWord m (space q)
  have value : v.toNat = DropSpaceRecords.readWord m (space q) := StreamAdvance.wordNat _ _
  unfold discarded
  rw [← value, BitVec.testBit_toNat]
  have mask : v &&& 4 = if v.getLsbD 2 then 4 else 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_and, show (4 : Address) = BitVec.ofNat 64 (2^2) from rfl]
    by_cases h : j = 2
    · subst j;cases b : v.getLsbD 2 <;> simp_all only [b, Bool.false_and, Bool.true_and, if_true, Bool.false_eq_true,if_false] <;> rfl
    · have z : Nat.testBit 4 j = false := by
        change Nat.testBit (2^2) j = false
        rw [Nat.testBit_two_pow];simp [h,Ne.symm h]
      cases v.getLsbD 2 <;> simp [BitVec.getLsbD_ofNat,z]
  change (v &&& 4 != 0) = _
  rw [mask]
  cases v.getLsbD 2 <;> rfl

end Quic.DiscardSpace.Registered
