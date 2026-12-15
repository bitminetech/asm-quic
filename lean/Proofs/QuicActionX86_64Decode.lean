import Expected.QuicActionX86_64
import Proofs.QuicActionMemory
import Proofs.QuicRd8X86_64

namespace Quic.Action.X86_64
open X86 Quic.Baseline Registered Quic.Put24.Contract
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false

def op : Nat → Instr
  | 0 => ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 16}), 4⟩
  | 4 => ⟨.mov .q (.reg .r8) (.mem {base := some .rdi}), 3⟩
  | 7 => ⟨.lea .q .rax {base := some .rcx, disp := 24}, 4⟩
  | 11 => ⟨.bin .sub .q (.reg .r8) (.reg .rax), 3⟩
  | 14 => ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 8}), 4⟩
  | 18 => ⟨.bin .cmp .q (.reg .r8) (.reg .r9), 3⟩
  | 21 => ⟨.jcc .b 55, 2⟩
  | 23 => ⟨.mov .q (.reg .r10) (.mem {base := some .rsi}), 3⟩
  | 26 => ⟨.lea .q .r11 {base := some .rdi, index := some .rax}, 4⟩
  | 30 => ⟨.mov .q (.mem {base := some .r11}) (.reg .r9), 3⟩
  | 33 => ⟨.mov .q (.mem {base := some .r11, disp := 8}) (.reg .r10), 4⟩
  | 37 => ⟨.lea .q .r8 {base := some .rcx, index := some .r9}, 4⟩
  | 41 => ⟨.bin .add .q (.reg .r11) (.imm 16), 4⟩
  | 45 => ⟨.bin .sub .q (.reg .r9) (.imm 16), 4⟩
  | 49 => ⟨.jcc .e 17, 2⟩
  | 51 => ⟨.mov .q (.mem {base := some .r11}) (.imm 0), 7⟩
  | 58 => ⟨.bin .add .q (.reg .r11) (.imm 8), 4⟩
  | 62 => ⟨.bin .sub .q (.reg .r9) (.imm 8), 4⟩
  | 66 => ⟨.jcc .ne (-17), 2⟩
  | 68 => ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.reg .r8), 4⟩
  | 72 => ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩
  | 75 => ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 77 => ⟨.ret, 1⟩
  | 78 => ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
  | 83 => ⟨.ret, 1⟩
  | _ => ⟨.ret, 1⟩

def width (n : Nat) : Nat :=
  ((encodings[offsets.idxOf n]?).map (fun row => row.1.length)).getD 0

theorem decoded (n : Nat) (mem : n ∈ offsets) :
    let len := width n
    n + len ≤ imageX86.length ∧ 0 < len ∧ (op n).len = len ∧
    decode ((List.range len).map fun i => imageX86[n+i]!) = some (op n) := by
  simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem roundtrip_writeN_in (m : Mem) : ∀ (n : Nat) (a v : BitVec 64) (k : Nat), k < n → n ≤ 8 →
    (m.writeN a v n).read (a + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8
  | 0, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, a, v, k, hk, hn => by
    show ((m.write a (v.setWidth 8)).writeN (a + 1) (v >>> 8) n).read (a + BitVec.ofNat 64 k) = _
    cases k with
    | zero =>
      rw [Quic.Rd8.X86_64.writeN_frame _ (a + 1) _ (v >>> 8) n (fun j hj e => by bv_omega),
        show a + BitVec.ofNat 64 0 = a by simp, Mem.read_write_same]
      simp
    | succ k =>
      rw [show a + BitVec.ofNat 64 (k + 1) = a + 1 + BitVec.ofNat 64 k by bv_omega,
        roundtrip_writeN_in _ n (a + 1) (v >>> 8) k (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2; omega


theorem wordEffect (m : Mem) (a v : Val) (valid : (Region.mk a 8).Valid) :
    (m.writeSize .q a v).read = writeWord m.read a v := by
  funext x
  by_cases h : (Region.mk a 8).Contains x
  · obtain ⟨i, hi, rfl⟩ := inBounds valid h
    unfold writeWord
    rw [insideOverwrite valid hi]
    change (m.writeN a v 8).read (a + BitVec.ofNat 64 i) = _
    rw [roundtrip_writeN_in m 8 a v i hi (by decide)]
    apply BitVec.eq_of_toNat_eq
    simp [byte, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth]
  · unfold writeWord
    rw [outsideOverwrite h]
    exact Quic.Rd8.X86_64.writeOutput_frame m a x v fun i hi eq => h (eq.symm ▸ addressIn valid hi)

end Quic.Action.X86_64
