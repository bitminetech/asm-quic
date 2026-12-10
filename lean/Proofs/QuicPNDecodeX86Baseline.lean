import Expected.QuicPNDecodeX86Baseline
import Proofs.QuicPNDecodeContract
import Proofs.QuicPNDecodeX86_64Fixed

namespace Quic.PNDecode.X86_64Fixed

open X86 Quic.Put24.Contract Registered

set_option maxRecDepth 4096

private theorem fetched_unique {base : Val} {s a b : Cpu} {es fs : List Event}
    (first : Fetched base s es a) (second : Fetched base s fs b)
    (same : es.length = fs.length) : es = fs ∧ a = b := by
  induction first generalizing b fs with
  | done =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | next => simp at same
  | next _ decoded _ ih =>
    cases second with
    | done => simp at same
    | next _ other tail =>
      cases Option.some.inj (decoded.symm.trans other)
      obtain ⟨rfl, rfl⟩ := ih tail (Nat.succ.inj same)
      exact ⟨rfl, rfl⟩

private theorem roundtrip_writeN_in (m : Mem) : ∀ (n : Nat) (a v : BitVec 64) (k : Nat), k < n → n ≤ 8 →
    (m.writeN a v n).read (a + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8
  | 0, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, a, v, k, hk, hn => by
    show ((m.write a (v.setWidth 8)).writeN (a + 1) (v >>> 8) n).read (a + BitVec.ofNat 64 k) = _
    cases k with
    | zero =>
      rw [writeN_frame _ (a + 1) _ (v >>> 8) n (fun j hj e => by bv_omega),
        show a + BitVec.ofNat 64 0 = a by simp, Mem.read_write_same]
      simp
    | succ k =>
      rw [show a + BitVec.ofNat 64 (k + 1) = a + 1 + BitVec.ofNat 64 k by bv_omega,
        roundtrip_writeN_in _ n (a + 1) (v >>> 8) k (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2; omega

private theorem baseline (os : OS) : Baseline.Equal (registered os).Requirements := by
  apply equal_from_fetched
  · intro load s admitted
    obtain ⟨entry⟩ := admitted
    obtain ⟨t, steps, ram, status, rsp, ret, live, regs, controls⟩ := equal.1 _ _ _ _ _ entry.core
    have schedule : fixedTrace load.actualEntry s = Registered.trace os.profile ((registered os).publicKey load s) := by
      cases os <;> rfl
    have stored : t.mem = (registered os).store s ((registered os).input s).word := ram
    refine ⟨t, ⟨schedule ▸ steps, ?_⟩, ⟨stored, ?_, ?_⟩,
      ⟨ret.trans entry.link, rsp, live, regs, controls⟩, congrArg some status⟩
    · cases os <;> rfl
    · intro a outside
      change t.mem.read a = s.mem.read a
      rw [stored]
      exact writeOutput_frame _ _ _ _ outside
    · intro i hi
      change some (t.mem.read (argument s 3 + BitVec.ofNat 64 i)) =
        some ((((registered os).input s).word >>> (8 * i)).setWidth 8)
      rw [stored]
      exact congrArg some (roundtrip_writeN_in _ 8 _ _ i hi (by decide))
  · intro load s left right a b first second
    exact fetched_unique first.1 second.1 (first.2.trans second.2.symm)
  · intro load s admitted
    obtain ⟨entry⟩ := admitted
    apply Registered.footprint_from_extent
    cases os <;> exact entry.core.codeExtent

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.PNDecode.X86_64Fixed
