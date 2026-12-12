import Expected.QuicHeapAllocX86

namespace Quic.HeapAlloc.X86_64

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

theorem site_bound {off : Nat} (h : off ∈ sites) : off < 226 := by
  have bound : ∀ i ∈ sites, i < 226 := by decide +kernel
  exact bound off h

theorem site_injective {base : Val} {i j : Nat} (hi : i ∈ sites) (hj : j ∈ sites)
    (pc : addr base i = addr base j) : i = j := by
  have a := congrArg (· - base) pc
  have iBound := site_bound hi
  have jBound := site_bound hj
  simp only [addr, BitVec.add_comm base, BitVec.add_sub_cancel] at a
  have b := congrArg BitVec.toNat a
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show j < 2^64 by omega)] using b

theorem first_return_unique {base : Val} {s u t : Cpu} {xs ys : List Event}
    (x : Steps base xs s u) (y : Steps base ys s t) (h : u.rip = t.rip)
    (outside : ∀ i ∈ sites, u.rip ≠ addr base i) : xs = ys ∧ u = t := by
  induction x generalizing ys t with
  | nil s =>
    cases y with
    | nil => exact ⟨rfl, rfl⟩
    | next site pc _ _ _ => exact False.elim (outside _ site pc)
  | @next s u off ins xs site pc live fetch rest ih =>
    cases y with
    | nil => exact False.elim (outside _ site (h.trans pc))
    | @next _ t j ins' ys site' pc' _ fetch' tail =>
      have same := site_injective site site' (pc.symm.trans pc')
      subst j
      have eq := Option.some.inj (fetch.symm.trans fetch')
      subst ins'
      obtain ⟨rfl, rfl⟩ := ih tail h outside
      exact ⟨rfl, rfl⟩

end Quic.HeapAlloc.X86_64
