import Expected.QuicExpandLabelMemory
import Proofs.QuicExpandLabelLayout

namespace Quic.ExpandLabel

open Quic.HkdfExtract (Addr within atByte inside plus Stack)
set_option maxRecDepth 12000
open Crypto.HMACSHA256 (EncodedByteList)
variable {low a : Addr} {p : Args} {k n i j : Nat} {m t : Reader} {mem : Arm64.Memory}

theorem Span.away (h : Span low n a k) (hi : i < k) : ¬ within low n (atByte a i) :=
  h.apart _ (inside h.bound hi)

@[simp] theorem collect_size (m : Reader) (a : Addr) (k : Nat) : (collect m a k).length = k := by
  simp [collect]

theorem collect_split (m : Reader) (a : Addr) (i j : Nat) :
    collect m a (i+j) = collect m a i ++ collect m (atByte a i) j := by
  simp only [collect,List.range_add,List.map_append,List.map_map,Function.comp_def,plus]

theorem collect_eq (h : ∀ i < n, m (atByte a i) = t (atByte low i)) :
    collect m a n = collect t low n := by
  apply List.map_congr_left
  intro i hi
  rw [h i (List.mem_range.mp hi)]

theorem Buffers.valid (h : Buffers low n p) : Admitted (input p m) := by
  simp only [Admitted,input,collect_size]
  exact ⟨trivial,h.labelLen,h.contextLen,h.length⟩

theorem equal_size (p : Args) (m t : Reader) : SameSize (input p m) (input p t) := by
  simp [SameSize,input]

theorem pack {xs : List UInt8}
    (cap : mem.read64 a = BitVec.ofNat 64 k)
    (off : mem.read64 (a+8) = 24)
    (len : mem.read64 (a+16) = BitVec.ofNat 64 xs.length)
    (bytes : collect mem.read8 (atByte a 24) xs.length = xs) :
    EncodedByteList mem a ⟨k,24,xs.toByteArray⟩ := by
  refine ⟨cap,off,?_,?_⟩
  · simpa [ByteArray.size] using len
  · intro i
    have hi : i.val < xs.length := by
      have sz : xs.toByteArray.size = xs.length := by simp [ByteArray.size]
      exact Nat.lt_of_lt_of_eq i.isLt sz
    have eq := congrArg (fun ys => ys[i.val]?) bytes
    dsimp only at eq
    rw [getElem?_pos (collect mem.read8 (atByte a 24) xs.length) i.val (by simpa only [collect_size] using hi),getElem?_pos xs i.val hi] at eq
    simp only [collect,List.getElem_map,List.getElem_range,Option.some.injEq] at eq
    change mem.read8 (atByte a (24+i.val)) = xs.toByteArray[i.val]!.toBitVec
    rw [← plus,getElem!_pos xs.toByteArray i.val i.isLt,ByteArray.getElem_eq_getElem_data]
    have data : xs.toByteArray.data = xs.toArray := by simp
    simp only [data,List.getElem_toArray,← eq]

end Quic.ExpandLabel
