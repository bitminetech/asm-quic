import Proofs.QuicHeapAllocX86Memory
import Proofs.QuicCertExtsX86After

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


theorem framePair (e : Loaded load a) (f : Framed a s) (v w : Address)
    (ok : inside ((buffers a).scratch os.profile) v 2)
    (eq : t.mem = s.mem.writeSize .w v w) : Framed a t := by
  apply f.extend
  rw [eq]
  intro q no
  exact Quic.HeapAlloc.X86_64.writeN_other s.mem v q w 2
    (fun j hj h => no (h ▸ e.geometry.write_byte (.inr ok) hj))


theorem putHalf (e : Loaded load a) {v : Address} {i k : Nat}
    (cell : RowCell os.profile a.b v i) (small : k < 2^16) (f : Framed a s)
    (store : t.mem = s.mem.writeSize .w v (Value.trunc .w (BitVec.ofNat 64 k))) :
    Framed a t ∧ bytes t.mem = (Write.mk i 2 k).apply (bytes s.mem) := by
  have fit : v.toNat+2 ≤ 2^64 := subvalid e.geometry.scratch cell.scratch
  refine ⟨framePair e f _ _ cell.scratch store,?_⟩
  have trunc : Value.trunc .w (BitVec.ofNat 64 k) = BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    simp only [Value.trunc,Size.mask,BitVec.toNat_and]
    change (BitVec.ofNat 64 k).toNat &&& (2^16-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2^64),Nat.mod_eq_of_lt small]
  rw [store,trunc,←cell.offset]
  funext j
  have eq := Quic.HeapAlloc.X86_64.writeN_bytes s.mem v.toNat (BitVec.ofNat 64 k) 2 (by decide) fit j
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
  refine eq.trans ?_
  unfold Write.apply
  dsimp only
  split
  · rename_i hit
    apply UInt8.toNat_inj.mp
    simp [EthLib.Base.ByteOrder.toLE,Vector.getD,show j-v.toNat < 2 by omega,
      BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (by omega : k < 2^64)]
  · rfl

end Quic.CertExts.X86_64
