import Expected.QuicV2X86_64Fetch
import X86.Theorems

namespace Quic.V2.X86_64
open X86 Quic.Baseline

set_option maxRecDepth 9000
set_option maxHeartbeats 6400000

def inst (i : Fin encodings.length) : Instr := encodings[i.val].2

def offset (i : Fin encodings.length) := offsets[i.val]'(by exact i.isLt)

theorem offsetFits (i : Fin encodings.length) : offset i < 219 :=
  (by decide +kernel : ∀ j : Fin encodings.length, offset j < 219) i

theorem tableBound (i : Fin encodings.length) :
    offset i + width (offset i) ≤ image.length :=
  (by decide +kernel : ∀ j : Fin encodings.length, offset j + width (offset j) ≤ image.length) i

theorem tableDecoded (i : Fin encodings.length) :
    decoder ((List.range (width (offset i))).map (fun j => image[offset i + j]!)) = some (inst i) :=
  (by decide +kernel : ∀ j : Fin encodings.length,
    decoder ((List.range (width (offset j))).map (fun k => image[offset j + k]!)) = some (inst j)) i

theorem fetchImage (base : Val) (s : Cpu) (i : Fin encodings.length)
    (img : Image base s) (pc : s.rip = atOffset base (offset i)) :
    fetch base s = some (inst i) := by
  have ptr : s.rip - base = BitVec.ofNat 64 (offset i) := by
    rw [pc]
    unfold atOffset
    bv_omega
  unfold fetch
  rw [ptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := offsetFits i; omega)]
  have same : (List.range (width (offset i))).map
      (fun j => UInt8.ofBitVec (s.mem.read (atOffset s.rip j))) =
      (List.range (width (offset i))).map (fun j => image[offset i + j]!) := by
    apply List.map_congr_left
    intro j hj
    have mem := tableBound i
    have jBound := List.mem_range.mp hj
    rw [pc]
    have sum : atOffset (atOffset base (offset i)) j = atOffset base (offset i + j) := by
      simp [atOffset, BitVec.ofNat_add, BitVec.add_assoc]
    rw [sum, img _ (by omega)]
  rw [same]
  exact tableDecoded i


end Quic.V2.X86_64
