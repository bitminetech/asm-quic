import Expected.QuicDerIntGetX86_64Baseline

set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

namespace Quic.DerIntGet.X86_64
open X86
open Quic.Baseline (Address)

def offset (i : Fin encodings.length) := offsets[i.val]'(by exact i.isLt)

private theorem offsetFits (i : Fin encodings.length) : offset i < 215 :=
  (by decide +kernel : ∀ j : Fin encodings.length, offset j < 215) i

private theorem tableBound (i : Fin encodings.length) :
    offset i + width (offset i) ≤ image.length :=
  (by decide +kernel : ∀ j : Fin encodings.length, offset j + width (offset j) ≤ image.length) i

private theorem tableDecoded (i : Fin encodings.length) :
    decode ((List.range (width (offset i))).map (fun j => image[offset i + j]!)) = some (inst i) :=
  (by decide +kernel : ∀ j : Fin encodings.length,
    decode ((List.range (width (offset j))).map (fun k => image[offset j + k]!)) = some (inst j)) i

theorem fetchImage (base : Address) (s : Cpu) (i : Fin encodings.length)
    (img : HasImage base s.mem) (pc : s.rip = address base (offset i)) :
    fetch base s = some (inst i) := by
  have ptr : s.rip - base = BitVec.ofNat 64 (offset i) := by
    rw [pc]
    unfold address
    bv_omega
  unfold fetch
  rw [ptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := offsetFits i; omega)]
  have same : (List.range (width (offset i))).map
      (fun j => UInt8.ofBitVec (s.mem.read (address s.rip j))) =
      (List.range (width (offset i))).map (fun j => image[offset i + j]!) := by
    apply List.map_congr_left
    intro j hj
    have mem := tableBound i
    have jBound := List.mem_range.mp hj
    rw [pc]
    have sum : address (address base (offset i)) j = address base (offset i + j) := by
      simp [address, BitVec.ofNat_add, BitVec.add_assoc]
    rw [sum, img _ (by omega)]
  dsimp only
  rw [same]
  exact tableDecoded i

end Quic.DerIntGet.X86_64
