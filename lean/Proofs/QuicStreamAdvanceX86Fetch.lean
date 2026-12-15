import Expected.QuicStreamAdvanceX86
import Proofs.QuicHeapFreeX86Fetch

namespace Quic.StreamAdvance.X86_64

open X86 Quic.Baseline Quic.StreamAdvance.Registered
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

theorem nextAt {base callee : Address} {s u t : Cpu} {events} (off : Nat) (i : Instr)
    (site : off ∈ x86Sites) (image : readsImage s.mem.read base x86Image)
    (pc : s.rip = addr base off) (live : s.ms = none)
    (decoded : decode ((x86Image.drop off).take (width off)) = some i)
    (exec : step i s = u) (tail : Steps base callee events u t) :
    Steps base callee (observe base off s :: events) s t :=
  .wrapper site pc live (fetchAt base s off i image site decoded) (exec.symm ▸ tail)

theorem steps_append {base callee : Address} {s u t : Cpu} {xs ys}
    (x : Steps base callee xs s u) (y : Steps base callee ys u t) : Steps base callee (xs ++ ys) s t := by
  induction x with
  | stop => exact y
  | wrapper site pc live loaded _ ih => exact .wrapper site pc live loaded (ih y)
  | callee site pc live loaded _ ih => exact .callee site pc live loaded (ih y)

theorem embed_callee {base callee : Address} {s t : Cpu} {events}
    (run : Quic.HeapFree.X86_64.Steps callee events s t) : Steps base callee events s t := by
  induction run with
  | nil => exact .stop _
  | next site pc live loaded _ ih => exact .callee site pc live loaded ih

theorem actual_release {os : OS} {l : Load os.profile} {a : Invocation os} (h : Loaded l a) :
    a.callee.actualCall = l.actualEntry + 163 ∧
    a.callee.actualEntry = l.actualEntry + 168 - 48680 ∧
    Quic.HeapFree.Registered.returnPC a.callee = l.actualEntry + 168 := by
  have entry := h.incoming.1
  obtain ⟨target, site, slide⟩ := h.link
  unfold Quic.HeapFree.Registered.returnPC
  rw [a.callee.entryIdentity, a.callee.callIdentity, l.entryIdentity, target, site, slide, entry]
  cases os <;> (simp only [OS.profile, Quic.StreamDropRx.X86_64.OS.profile, linkMap, Quic.Put24.Contract.Profile.callLength]; bv_omega)

end Quic.StreamAdvance.X86_64
