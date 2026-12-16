import Expected.QuicHandshakeCompleteX86Local
import Proofs.QuicHeapFreeX86Fetch

namespace Quic.HandshakeComplete.Machine.X86_64

open X86 Quic.Baseline Quic.HandshakeComplete.Registered
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem image_partition :
    x86Sites.map (fun off => (decode ((x86Image.drop off).take (width off))).map (·.len)) =
      x86Sites.map (fun off => some (width off)) := by decide +kernel

theorem width_fits (off : Nat) (site : off ∈ x86Sites) : off + width off ≤ x86Image.length := by
  have both : ∀ i ∈ x86Sites, i + width i ≤ x86Image.length := by decide +kernel
  exact both off site

theorem fetchAt (base : Address) (s : Cpu) (off : Nat) (i : Instr)
    (loaded : readsImage s.mem.read base x86Image) (site : off ∈ x86Sites)
    (decoded : decode ((x86Image.drop off).take (width off)) = some i) :
    fetch base off s = some i := by
  have fit := width_fits off site
  have map : (List.range (width off)).map (fun j => UInt8.ofBitVec (s.mem.read (addr base (off + j)))) =
      (x86Image.drop off).take (width off) := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, List.length_take, List.length_drop]
      rw [Nat.min_eq_left (by omega)]
    · intro j hj hj'
      have jFit : j < width off := by simpa only [List.length_map, List.length_range] using hj
      have bound : off + j < x86Image.length := by omega
      simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
      change UInt8.ofBitVec (s.mem.read (base + BitVec.ofNat 64 (off + j))) = _
      rw [loaded _ bound]
  unfold fetch
  rw [map]
  exact decoded

end Quic.HandshakeComplete.Machine.X86_64
