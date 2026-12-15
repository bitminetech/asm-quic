import Expected.QuicStreamResetLocalX86Machine
import Proofs.QuicHeapFreeX86Fetch

namespace Quic.StreamResetLocal.X86_64

open X86 Quic.Baseline Quic.StreamResetLocal.Registered
open Quic.Put24.Contract (Load)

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

theorem nextAt {base : Address} {s u t : Cpu} {events} (off : Nat) (i : Instr)
    (site : off ∈ x86Sites) (image : readsImage s.mem.read base x86Image)
    (pc : s.rip = addr base off) (live : s.ms = none)
    (decoded : decode ((x86Image.drop off).take (width off)) = some i)
    (exec : step i s = u) (tail : Steps base events u t) :
    Steps base (observe base off s :: events) s t :=
  .wrapper site pc live (fetchAt base s off i image site decoded) (exec.symm ▸ tail)

theorem steps_append {base : Address} {s u t : Cpu} {xs ys}
    (x : Steps base xs s u) (y : Steps base ys u t) : Steps base (xs ++ ys) s t := by
  induction x with
  | stop => exact y
  | wrapper site pc live loaded _ ih => exact .wrapper site pc live loaded (ih y)

end Quic.StreamResetLocal.X86_64
