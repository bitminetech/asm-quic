import Expected.QuicAllocSlotX86

namespace Quic.AllocSlot.X86_64

open X86 Registered

theorem image_partition : (sites.map (fun off => (decode (image.drop off)).map (·.len)))
    = (sites.map (fun off => some (width off))) := by decide +kernel

theorem fetchAt (base : Val) (s : Cpu) (off : Nat) (i : Instr)
    (img : HasImage base s.mem) (pc : s.rip = addr base off) (bound : off < 2^64)
    (decoded : decode (image.drop off) = some i) : fetch base s = some i := by
  have mapped : (List.range image.length).map (fun j => UInt8.ofBitVec (s.mem.read (addr base j))) = image := by
    apply List.ext_getElem
    · simp
    · intro j h hj
      simp [List.getElem_map, List.getElem_range, img j hj,
        List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  unfold fetch
  rw [mapped, pc]
  have sub : addr base off - base = BitVec.ofNat 64 off := by
    unfold addr
    rw [BitVec.add_comm]
    exact BitVec.add_sub_cancel _ _
  rw [sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  exact decoded

theorem nextAt {base : Val} {s u t : Cpu} {events : List Event}
    (off : Nat) (i : Instr) (site : off ∈ sites)
    (im : HasImage base s.mem) (live : s.ms = none) (pc : s.rip = addr base off)
    (bound : off < 2^64) (decode : decode (image.drop off) = some i)
    (exec : step i s = u) (tail : Steps base events u t) :
    Steps base (observe base off s :: events) s t :=
  .next site pc live (fetchAt base s off i im pc bound decode) (exec.symm ▸ tail)

theorem steps_append {base : Val} {s u t : Cpu} {a b : List Event}
    (x : Steps base a s u) (y : Steps base b u t) : Steps base (a ++ b) s t := by
  induction x with
  | nil => exact y
  | next site pc live fetch _ ih => exact .next site pc live fetch (ih y)

theorem writeN_other (m : Mem) (p q v : Val) (n : Nat)
    (apart : ∀ i : Nat, i < n → q ≠ p + BitVec.ofNat 64 i) :
    (m.writeN p v n).read q = m.read q := by
  induction n generalizing m p v with
  | zero => rfl
  | succ n ih =>
    unfold Mem.writeN
    rw [ih _ _ _ ?_, Mem.read_write_ne _ _ _ _ (by simpa using apart 0 (by omega))]
    intro i hi
    have eq : p + 1 + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i+1) := by
      rw [BitVec.ofNat_add]
      change p + 1 + BitVec.ofNat 64 i = p + (BitVec.ofNat 64 i + 1)
      rw [BitVec.add_assoc, BitVec.add_comm (1 : Val)]
    rw [eq]
    exact apart (i+1) (by omega)

def CodeApart (base p : Val) (count : Nat) : Prop :=
  ∀ i, i < count → ∀ j, j < image.length → p + BitVec.ofNat 64 i ≠ addr base j

theorem image_write (base p value : Val) (m : Mem) (size : Size)
    (h : HasImage base m) (apart : CodeApart base p size.bytes) :
    HasImage base (m.writeSize size p value) := by
  intro i hi
  unfold Mem.writeSize
  rw [writeN_other, h i hi]
  intro j hj
  exact (apart j hj i hi).symm

end Quic.AllocSlot.X86_64
