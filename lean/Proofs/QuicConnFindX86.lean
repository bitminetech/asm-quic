import Expected.QuicConnFindX86
import Proofs.QuicConnFindContract
import Proofs.QuicRd8X86_64

namespace Quic.ConnFind.X86_64

open X86 Quic.Baseline Quic.Put24.Contract Registered
open Quic.Rd8.X86_64 (cleared clearRax ret writeOutput_frame output_preserves_return allOnes)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 1048576
set_option maxHeartbeats 7000000

theorem image_matches (os : OS) : rows.flatMap (fun (_, bytes, _) => bytes) = image os.profile := by
  cases os <;> decide +kernel

theorem bytes_cover_sites (os : OS) :
    rows.map (fun (off, bytes, _) => (off, bytes.length)) = sites os.profile := by
  cases os <;> decide +kernel

private theorem loadedByte {base : Word} {m : Mem}
    (loaded : memoryImage base m = image .linuxX86) (i : Nat) (hi : i < 70) :
    UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)) = (image .linuxX86)[i]! := by
  have h := congrArg (fun l : List UInt8 => l[i]!) loaded
  have atRange : (List.range 70)[i]? = some i := by
    rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_range]
  simpa [memoryImage, List.getElem!_eq_getElem?_getD, atRange] using h

private theorem fetchedAt {base target : Word} {s t u : Cpu}
    {events : List Registered.TraceEvent} {i : Instr} {event : Registered.TraceEvent}
    (n : Nat) (bytes : List UInt8) (bounded : n + bytes.length ≤ 70) (siteBounded : n < 70)
    (loaded : memoryImage base s.mem = image .linuxX86)
    (running : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 n)
    (notReturn : base + BitVec.ofNat 64 n ≠ target)
    (select : rows.find? (fun row => row.1 == n) = some (n, bytes, i))
    (same : ∀ j, j < bytes.length → (image .linuxX86)[n+j]! = bytes[j]!)
    (seen : observe s i = event)
    (next : step i s = t) (tail : Fetched base target t events u) :
    Fetched base target s (event :: events) u := by
  rw [← seen]
  apply Fetched.next running (by simpa [pc] using notReturn)
  · unfold fetch
    rw [pc, BitVec.add_comm base, BitVec.add_sub_cancel]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2^64 by omega), select, Option.bind_some]
    have actual : (List.range bytes.length).map
        (fun j => UInt8.ofBitVec (s.mem.read (base + BitVec.ofNat 64 n + BitVec.ofNat 64 j))) = bytes := by
      apply List.ext_getElem
      · simp
      · intro j h1 h2
        simp only [List.getElem_map, List.getElem_range]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, loadedByte loaded _ (by omega), same j h2]
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    simp [BitVec.add_comm (BitVec.ofNat 64 n) base, actual]
  · rw [next]
    exact tail

private theorem stableImage {base output value : Val} {m : Mem}
    (loaded : memoryImage base m = image .linuxX86)
    (apart : ∀ i j, i < 70 → j < 8 → base + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j) :
    memoryImage base (m.writeSize .q output value) = image .linuxX86 := by
  rw [← loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  exact congrArg UInt8.ofBitVec (writeOutput_frame m output _ value (fun j hj => apart i j (List.mem_range.mp hi) hj))

private theorem wordByte (m : Mem) (p w : Val) (i : Nat) (hi : i < 8) :
    (m.writeSize .q p w).read (p + BitVec.ofNat 64 i) = (w >>> (8 * i)).setWidth 8 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Mem.writeSize, Mem.writeN, Mem.write, Mem.read, BitVec.add_assoc, ← BitVec.shiftRight_add]

private theorem unique {base target : Word} {s a b : Cpu} {left right : List Registered.TraceEvent}
    (ha : Fetched base target s left a) (hb : Fetched base target s right b) :
    a = b ∧ left = right := by
  induction ha generalizing right b with
  | done s pc => cases hb with
    | done => exact ⟨rfl, rfl⟩
    | next _ separate => exact (separate pc).elim
  | next _ separate instruction _ ih =>
    cases hb with
    | done _ pc => exact (separate pc).elim
    | next _ _ other remaining =>
      cases Option.some.inj (instruction.symm.trans other)
      obtain ⟨rfl, rfl⟩ := ih remaining
      exact ⟨rfl, rfl⟩

private def scale (factor : Val) : Instr := ⟨.imulr .q .rax (.reg .rax) (some factor), 7⟩

private def scaled (factor : Val) (s : Cpu) : Cpu :=
  let (sf, s₁) := s.undefBit
  let (zf, s₂) := s₁.undefBit
  let (af, s₃) := s₂.undefBit
  let (pf, s₄) := s₃.undefBit
  let overflow := Value.imulOverflow .q s.regs.rax factor
  {s₄ with
    regs := {s.regs with rax := s.regs.rax * factor}
    flags := Flags.mulFlags overflow sf zf af pf s.flags
    rip := s.rip + 7}

private theorem signed_qword (word : Val) : Value.sval .q word = word.toInt := by
  rw [BitVec.toInt_eq_msb_cond]
  simp only [Value.sval, Value.uval, Value.trunc_q]
  rfl

private theorem scale_low (word factor : Val) : (Value.imulPair .q word factor).1 = word * factor := by
  unfold Value.imulPair
  rw [signed_qword, signed_qword]
  let product := word.toInt * factor.toInt
  change BitVec.ofNat 64 ((product % 2 ^ 128).toNat % 2 ^ 64) = word * factor
  have nonnegative := Int.emod_nonneg product (by decide : (2 : Int) ^ 128 ≠ 0)
  have reduced := congrArg Int.toNat (Int.emod_emod_of_dvd product
    (by decide : (2 : Int) ^ 64 ∣ (2 : Int) ^ 128))
  rw [Int.toNat_emod (hx := nonnegative) (hy := (by decide : 0 ≤ (2 : Int) ^ 64))] at reduced
  change (product % 2 ^ 128).toNat % 2 ^ 64 = (product % 2 ^ 64).toNat at reduced
  rw [reduced]
  have bound : (product % 2 ^ 64).toNat < 2 ^ 64 := by
    have positive : 0 < (2 : Int) ^ 64 := by decide
    have smaller := Int.emod_lt_of_pos product positive
    omega
  have word_eq : BitVec.ofNat 64 (product % 2 ^ 64).toNat = BitVec.ofInt 64 product := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofInt, Nat.mod_eq_of_lt bound]
    exact Int.emod_lt_of_pos _ (by decide)
  rw [word_eq]
  rw [show product = word.toInt * factor.toInt by rfl, BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt]

private theorem scale_effect (factor : Val) (s : Cpu) (live : s.ms = none) :
    step (scale factor) s = scaled factor s := by
  simp [scale, scaled, step, Cpu.stopped, live, Op.lockIllegal, X86.imulrEncodable,
      Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask,
      show (Size.q != Size.b) = true by decide]
  rw [show s.regs.rax &&& 18446744073709551615#64 = s.regs.rax by exact BitVec.and_allOnes]
  rw [show factor &&& 18446744073709551615#64 = factor by exact BitVec.and_allOnes, scale_low]
  exact ⟨rfl, rfl⟩

end Quic.ConnFind.X86_64
