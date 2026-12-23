import Proofs.QuicHpCoreARM64Ready

namespace Quic.HpCore.ARM64
open Arm64 Quic.Baseline
open Quic.HpMask (zeroInput encrypted encrypted_block encrypted_size)
open Crypto.AES128CTR.ARM64
open Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope Region)
open Crypto.ChaCha20 (atByte)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
variable {os : OS} {base : Address} {s t u v : State} {scope : BorrowScope}

theorem Prepared.zeros (p : Prepared os base s t scope) (i : Nat) (hi : i < zeroInput.bytes.size) :
    t.mem.read8 (atByte (wrapperSource t).base i) = zeroInput.bytes[i].toBitVec := by
  have b := p.input.bytes ⟨i,hi⟩
  change t.mem.read8 (reg t 2 + BitVec.ofNat 64 (24+i)) = zeroInput.bytes[i]!.toBitVec at b
  rw [BitVec.ofNat_add,← BitVec.add_assoc,getElem!_pos zeroInput.bytes i hi] at b
  unfold atByte wrapperSource
  rw [p.offset]
  exact b

theorem blockByte (k c : Block) (i : Fin 16) :
    (encrypted k c).bytes[i.val]'(by rw [encrypted_size];exact i.isLt) =
    (Quic.HpMask.block k c)[i] := by
  have eq := congrArg (fun xs : List UInt8 => xs[i.val]?) (encrypted_block k c)
  simp only [Array.getElem?_toList, Vector.getElem?_toList] at eq
  have lim : i.val < (encrypted k c).bytes.data.size := by
    change i.val < (encrypted k c).bytes.size
    rw [encrypted_size];exact i.isLt
  rw [getElem?_pos (encrypted k c).bytes.data i.val lim, getElem?_pos (Quic.HpMask.block k c) i.val i.isLt] at eq
  exact Option.some.inj eq

structure Returned (s t u : State) : Prop where
  abi : NativeReturn t u
  status : reg u 0 = 0
  bytes : ∀ i : Fin 16, u.mem.read8 (reg t 3 + 24 + BitVec.ofNat 64 i.val) =
    (expected (pointers s) s.mem.read8)[i].toBitVec
  frame : ∀ p, ¬(wrapperStackRegion t).Contains p →
    ¬(⟨reg t 3 + 8,32⟩ : Crypto.Baseline.Region).Contains p → u.mem.cells p = t.mem.cells p

theorem Prepared.invoke (p : Prepared os base s t scope) :
    ∃ u, ScopedReturn (childPC os base) scope t u (wrapperSuccessEvents t) ∧
      (wrapperSuccessEvents t).length ≤ wrapperSuccessBudget 16 ∧ Returned s t u := by
  have size : zeroInput.bytes.size = (inputCount t).toNat := by rw [p.count];rfl
  obtain ⟨events,run,rfl',bound,status,_,_,_,bytes,frame⟩ :=
    wrapper_success_of_regions _ t p.regions (keyBytes s) (sampleBytes s) zeroInput.bytes p.room
      p.keyAt size p.zeros p.sampleAt p.pc p.live p.code p.literals p.permissions
  rw [rfl'] at run bound
  rw [p.count] at bound
  refine ⟨_,run,bound,run.returns,status,?_,?_⟩
  · intro i
    exact (bytes i.val i.isLt).trans (congrArg UInt8.toBitVec (blockByte (keyBytes s) (sampleBytes s) i))
  · intro a off sep
    apply frame a off
    unfold wrapperWritten
    rw [p.count]
    exact sep

#print axioms Prepared.invoke

end Quic.HpCore.ARM64
