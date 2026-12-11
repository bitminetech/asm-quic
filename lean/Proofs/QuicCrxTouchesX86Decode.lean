import Models.QuicCrxTouchesX86_64

namespace Quic.CrxTouches.X86_64

open X86

theorem fetchAt (base : Val) (s : Cpu) (off : Nat) (i : Instr)
    (img : HasImage base s.mem) (pc : s.rip = addr base off) (bound : off < 2^64)
    (decoded : decode (image.drop off) = some i) : fetch base s = some i := by
  have mapped : (List.range image.length).map (fun j => UInt8.ofBitVec (s.mem.read (addr base j))) = image := by
    apply List.ext_getElem
    · simp
    · intro j h hj
      simp [List.getElem_map, List.getElem_range, img j hj, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  unfold fetch
  rw [mapped, pc]
  have sub : addr base off - base = BitVec.ofNat 64 off := by unfold addr; bv_omega
  rw [sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  exact decoded

theorem partition :
    sites.map (fun off => (decode (image.drop off)).map Instr.len) =
      [3,3,4,4,2,3,2,4,3,4,2,4,2,2,3,2,1].map some := by
  decide +kernel

end Quic.CrxTouches.X86_64
