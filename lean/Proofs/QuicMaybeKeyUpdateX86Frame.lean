import Expected.QuicMaybeKeyUpdateX86Entry
import Proofs.QuicMaybeKeyUpdateX86Decode
import Proofs.QuicMessageHashX86Direction

namespace Quic.MaybeKeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.MaybeKeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u : Cpu} {a : Val}

theorem width_fits (off : Nat) (site : off ∈ x86Sites) : off + width off ≤ x86Image.length := by
  have both : ∀ i ∈ x86Sites, i + width i ≤ x86Image.length := by decide +kernel
  exact both off site

theorem fetch_image (base : Val) (s : Cpu) (off : Nat) (i : Instr)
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


theorem Path.trans {xs ys} (h : Path base s xs t) (g : Path base t ys u) :
    Path base s (xs ++ ys) u := by
  induction h with
  | done => exact g
  | next site pc live decoded _ ih => exact .next site pc live decoded (ih g)

theorem one {off : Nat} {i : Instr} (m : readsImage s.mem.read base x86Image)
    (site : off ∈ x86Sites) (pc : s.rip = offset base off) (live : s.ms = none)
    (d : decode ((x86Image.drop off).take (width off)) = some i) (h : step i s = t) :
    Path base s [observe s i] t :=
  h ▸ Path.next site pc live (fetch_image base s off i m site d) (.done _)

end Quic.MaybeKeyUpdate.X86_64
