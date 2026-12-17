import Proofs.QuicStreamFreeX86Scalar
import Proofs.QuicStreamFreeX86Engine
import Proofs.QuicStreamFreeSite

namespace Quic.StreamFree.X86_64

open Quic.Baseline Quic.StreamFree.Registered
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Profile)

set_option maxHeartbeats 9000000
set_option maxRecDepth 32000

open X86

theorem image_partition :
    x86Sites.map (fun off => (decode ((x86Image.drop off).take (width off))).map (·.len)) =
      x86Sites.map (fun off => some (width off)) := by decide +kernel

theorem width_fits (off : Nat) (site : off ∈ x86Sites) : off + width off ≤ x86Image.length := by
  have both : ∀ i ∈ x86Sites, i + width i ≤ x86Image.length := by decide +kernel
  exact both off site

theorem fetch_image (base : Address) (s : Cpu) (off : Nat) (i : Instr)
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

theorem wrapperAt {prof : Profile} {p : Buffers} {s u t : Cpu} {es}
    {check : Part → Cpu → Prop} (geo : Geometry prof p) (size : (p.code prof).size = 296)
    (off : Nat) (i : Instr) (site : off ∈ x86Sites) (image : readsImage s.mem.read p.entry x86Image)
    (pc : s.rip = addr p.entry off) (live : s.ms = none)
    (decoded : decode ((x86Image.drop off).take (width off)) = some i)
    (exec : step i s = u) (ok : check .wrapper s) (tail : Path engine prof p check es u t) :
    Path engine prof p check (observe s i :: es) s t := by
  have small : off < 296 := (show ∀ j ∈ x86Sites, j < 296 by decide +kernel) off site
  refine .cons (part := .wrapper) rfl ?_ ⟨live, i, ?_, rfl, exec.symm⟩ ok tail
  · change (p.code prof).Contains s.rip
    rw [pc]
    exact geo.site .wrapper (d := off) (by change off < (p.code prof).size; omega)
  · change fetch p.entry (s.rip - p.entry).toNat s = some i
    rw [pc]
    unfold addr Quic.HeapFree.X86_64.addr
    rw [site_offset (by omega)]
    exact fetch_image _ _ _ _ image site decoded

end Quic.StreamFree.X86_64
