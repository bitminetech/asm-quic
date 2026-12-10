import Expected.QuicVlenX86Baseline
import Proofs.QuicVlenContract
import Proofs.QuicVlenX86_64
import Proofs.QuicVlenX86_64Decode

namespace Quic.Vlen.X86_64

open X86 Quic.Put24.Contract Registered

private theorem written_byte_bounded (m : Mem) : ∀ (n : Nat) (a v : BitVec 64) (k : Nat), k < n → n ≤ 8 →
    (m.writeN a v n).read (a + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8
  | 0, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, a, v, k, hk, hn => by
    show ((m.write a (v.setWidth 8)).writeN (a + 1) (v >>> 8) n).read (a + BitVec.ofNat 64 k) = _
    cases k with
    | zero =>
      rw [writeN_frame _ (a + 1) (v >>> 8) _ n (fun j hj e => by bv_omega),
        show a + BitVec.ofNat 64 0 = a by simp, Mem.read_write_same]
      simp
    | succ k =>
      rw [show a + BitVec.ofNat 64 (k + 1) = a + 1 + BitVec.ofNat 64 k by bv_omega,
        written_byte_bounded _ n (a + 1) (v >>> 8) k (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2; omega

/-- A read of `n` bytes from a memory whose byte at `a + k` is `v`'s byte `k`: `v`'s low `8n` bits. -/
private theorem image_write (m : Mem) (base out word : Val)
    (code : (Baseline.Region.mk base 53).Valid) (output : (Baseline.Region.mk out 8).Valid)
    (sep : (Baseline.Region.mk base 53).Disjoint ⟨out, 8⟩) :
    memoryImage base (m.writeSize .q out word) = memoryImage base m := by
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  apply writeSize_frame
  intro j hj eq
  exact sep _ (contains_offset _ code i (by simpa [bytes] using hi))
    (eq ▸ contains_offset _ output j hj)

set_option maxHeartbeats 2000000 in
private theorem step_keeps (s : Cpu) (base : Val) (i : Nat) (index : i < 14)
    (live : s.ms = none)
    (code : (Baseline.Region.mk base 53).Valid) (output : (Baseline.Region.mk s.regs.rsi 8).Valid)
    (sep : (Baseline.Region.mk base 53).Disjoint ⟨s.regs.rsi, 8⟩) :
    let t := step instructions[i]! s
    t.regs.rsi = s.regs.rsi ∧ ambient t = ambient s ∧ memoryImage base t.mem = memoryImage base s.mem := by
  have mask (x : Val) : x &&& 18446744073709551615#64 = x := by bv_decide
  have stored := image_write s.mem base s.regs.rsi s.regs.rax code output sep
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
      i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [instructions, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Op.lockIllegal,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.setRip, Regs.get, Regs.set, Ea.addr, Ea.offset, Value.trunc, Size.mask,
      Value.writeView, Flags.sub, Flags.logic, Flags.fromResult, ambient, stored, mask, Cpu.undefBit] <;>
    (try split) <;> first | rfl | simp_all [Cpu.setRipChecked, Cpu.halt] <;> split <;> simp

private theorem registered_run (base : Val) (s : Cpu) (entry : Entry base s)
    (image : memoryImage base s.mem = bytes) (n : Nat) (limit : n ≤ fuel s) :
    runFetched base s n =
      some (pathState s n, (List.range n).map fun i =>
        base + BitVec.ofNat 64 offsets[(path s)[i]!]!) ∧
    (pathState s n).regs.rsi = s.regs.rsi ∧ ambient (pathState s n) = ambient s ∧
      memoryImage base (pathState s n).mem = bytes := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, image⟩
  | succ n ih =>
    have index : n < fuel s := by omega
    obtain ⟨prev, rsi, ambientSame, codeSame⟩ := ih (by omega)
    have pc := path_pc base s entry n index
    have ins := path_index_bound s n index
    have decodeAt := congrArg (fun xs : List (Option Instr) => xs[(path s)[n]!]!) decode_image
    have decodeOk : decode (bytes.drop offsets[(path s)[n]!]!) = some instructions[(path s)[n]!]! := by
      have lb : (path s)[n]! < offsets.length := ins
      have rb : (path s)[n]! < instructions.length := ins
      simpa only [getElem!_pos, List.length_map, List.getElem_map, lb, rb] using decodeAt
    have fetched : fetch base (pathState s n) = some instructions[(path s)[n]!]! := by
      unfold fetch
      rw [codeSame, pc.1]
      have subtract : base + BitVec.ofNat 64 offsets[(path s)[n]!]! - base =
          BitVec.ofNat 64 offsets[(path s)[n]!]! := by bv_omega
      rw [subtract, BitVec.toNat_ofNat, Nat.mod_eq_of_lt _]
      · exact decodeOk
      · let i : Fin 14 := ⟨_, ins⟩
        exact (show ∀ i : Fin 14, offsets[i.val]! < 2 ^ 64 by decide +kernel) i
    have keep := step_keeps (pathState s n) base _ ins pc.2 entry.2.2.2.2.2.1
      (by simpa [rsi] using entry.2.2.2.1) (by simpa [rsi] using entry.2.2.2.2.2.2.2.1)
    refine ⟨?_, keep.1.trans rsi, keep.2.1.trans ambientSame, keep.2.2.trans codeSame⟩
    simp [runFetched, prev, Cpu.stopped, pc.2, fetched, pathState, List.range_succ, pc.1]

private theorem trace_eq (os : OS) (load : Load os.profile) (s : Cpu) :
    ((List.range (fuel s)).map fun i =>
      load.actualEntry + BitVec.ofNat 64 offsets[(path s)[i]!]!) =
      pcTrace os.profile ((registered os).publicKey load s) := by
  let v := (s.mem.readSize .q s.regs.rdi).toNat
  by_cases h1 : v < 64
  · cases os <;> dsimp only [v] at h1 <;>
      simp [fuel, path, h1, offsets, pcTrace, Registered.sites, registered, OS.profile, selectedWidth, List.range_succ] <;> rfl
  · by_cases h2 : v < 16384
    · cases os <;> dsimp only [v] at h1 h2 <;>
        simp [fuel, path, h1, h2, offsets, pcTrace, Registered.sites, registered, OS.profile, selectedWidth, List.range_succ] <;> rfl
    · by_cases h3 : v < 1073741824 <;> cases os <;> dsimp only [v] at h1 h2 h3 <;>
        simp [fuel, path, h1, h2, h3, offsets, pcTrace, Registered.sites, registered, OS.profile, selectedWidth, List.range_succ] <;> rfl

private theorem baseline (os : OS) : Baseline.Equal (registered os).Requirements := by
  apply equal_from_fetched
  · intro load s admitted
    obtain ⟨entry⟩ := admitted
    have replay := registered_run load.actualEntry s entry.core entry.image (fuel s) (Nat.le_refl _)
    have effect := path_effect load.actualEntry s entry.core
    refine ⟨pathState s (fuel s), ?_, ⟨effect.2.2.1, ?_⟩,
      ⟨effect.1.trans entry.link, effect.2.1, effect.2.2.2, replay.2.2.1⟩, ?_⟩
    · rw [← trace_eq os load s]
      exact replay.1
    · intro i hi
      change some ((pathState s (fuel s)).mem.read (s.regs.rsi + BitVec.ofNat 64 i)) = _
      rw [effect.2.2.1]
      exact congrArg some (written_byte_bounded _ 8 _ _ i hi (by decide))
    · change some (pathState s (fuel s)).regs.rax = _
      rw [effect.2.2.2]
  · intro load s left right a b first second
    exact congrArg Prod.fst (Option.some.inj (first.symm.trans second))
  · intro load s pcs t admitted fetched
    obtain ⟨entry⟩ := admitted
    have replay := registered_run load.actualEntry s entry.core entry.image (fuel s) (Nat.le_refl _)
    exact (congrArg Prod.snd (Option.some.inj (fetched.symm.trans replay.1))).trans (trace_eq os load s)
  · intro _ _
    rfl
  · intro load s admitted
    obtain ⟨entry⟩ := admitted
    apply footprint_from_extent
    · cases os <;> exact entry.core.2.2.2.2.2.1
    · exact selected_cases _

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.Vlen.X86_64
