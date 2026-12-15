import Proofs.QuicHeapAllocRoute
import Proofs.QuicPut24Contract

namespace Quic.HeapAlloc.Registered
open Quic.Baseline Quic.Put24.Contract

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000


theorem lowBytes (v : Nat) (w : Nat) (width : w = 4 ∨ w = 8) :
    EthLib.Base.ByteOrder.toLE w (v % 2^(8*w)) = EthLib.Base.ByteOrder.toLE w v := by
  apply Vector.ext
  intro j lt
  have small : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases width with rfl | rfl <;>
    rcases small with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | omega | (apply UInt8.toNat_inj.mp; simp [EthLib.Base.ByteOrder.toLE, Nat.shiftRight_eq_div_pow] <;> omega)

theorem lowWrite (addr w v : Nat) (width : w = 4 ∨ w = 8) (m : Bytes) :
    (Write.mk addr w (v % 2^(8*w))).apply m = (Write.mk addr w v).apply m := by
  funext j
  simp only [Write.apply,lowBytes v w width]

theorem readBound (p : Buffers) (m : Bytes) (d : Nat) : packed p m d < 2^64 := by
  have aux (xs : List UInt8) :
      xs.foldr (fun x n => x.toNat + 256*n) 0 < 256^xs.length := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have small := a.toBitVec.isLt
      change a.toNat < 256 at small
      rw [List.foldr_cons,List.length_cons,Nat.pow_succ]
      omega
  unfold packed readLE EthLib.Base.ByteOrder.ofLE
  rw [← Array.foldr_toList]
  have val := aux ((Vector.ofFn fun i : Fin 8 => stateBytes m p (d+i.val)).toArray.toList)
  simp only [Array.length_toList,Vector.size_toArray] at val
  exact val

theorem head_address (p : Buffers) (k : Nat) :
    p.state + BitVec.ofNat 64 k * 8 + 968 = p.state + BitVec.ofNat 64 (headField k) := by
  simp [headField,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_assoc,BitVec.add_comm]

theorem stateAdd (p : Buffers) (i j : Nat) :
    p.state + BitVec.ofNat 64 i + BitVec.ofNat 64 j = p.state + BitVec.ofNat 64 (i+j) := by
  rw [BitVec.add_assoc,BitVec.ofNat_add]

theorem usedStable (p : Buffers) (m : Bytes) (d want : Nat) (above : fixedBytes ≤ d) :
    packed p (commit p m [⟨d,4,want⟩,⟨d+4,4,0⟩]) heapUsedField = packed p m heapUsedField := by
  unfold packed commit
  rw [relocate_writes]
  apply read_preserved_below
  intro w mem
  unfold heapUsedField fixedBytes at *
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;> dsimp <;> omega

end Quic.HeapAlloc.Registered
