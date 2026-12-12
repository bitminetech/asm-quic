import Proofs.QuicCryptoUnackedX86Advance

namespace Quic.CryptoUnacked.X86_64

open X86 Baseline
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def frameTailTrace (base : Address) : List Access :=
  [idle base 32 4, idle base 33 2, idle base 34 2]

theorem frameAdvance {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {a : Cpu} (ready : Ready l.actualEntry (returnPC l) a)
    (here : a.rip = site l.actualEntry 32) {n : Nat} (limited : n < 6)
    (count : a.regs.rcx = .ofNat 64 (n+1)) :
    ∃ t, Walk l.actualEntry (returnPC l) (frameTailTrace l.actualEntry) a t ∧
      Ready l.actualEntry (returnPC l) t ∧ t.rip = site l.actualEntry 23 ∧ t.mem = a.mem ∧
      t.regs.rcx = .ofNat 64 n ∧ t.regs.rbx = address a.regs.rbx 16 ∧
      Kept a t [.rcx, .rbx] ∧ controlled a t := by
  let base := l.actualEntry
  let stop := returnPC l
  let a1 := addAt a .rbx 16 (site base 33)
  let a2 := decAt a1 .d .rcx (site base 34)
  let t := {a2 with rip := site base 23}
  have r1 := readyAdd ready .rbx 16 (site base 33)
  have r2 : Ready base stop a2 := ⟨r1.loaded, r1.live, r1.apart⟩
  have p1 : Walk base stop [idle base 32 4] a a1 := by
    apply stepLocal (i := 32) (by decide) ready here
      (ins := ⟨.bin .add .q (.reg .rbx) (.imm 16), 4⟩) rfl
    · simp [observe, here, base, idle]
    · have next : address a.rip 4 = site base 33 := here ▸ address_add base 124 4
      rw [addImmEffect _ _ _ _ ready.live, next]
  have p2 : Walk base stop [idle base 33 2] a1 a2 := by
    apply stepLocal (i := 33) (by decide) r1 rfl
      (ins := ⟨.un .dec .d (.reg .rcx), 2⟩) rfl rfl
    have next : address a1.rip 2 = site base 34 := address_add base 128 2
    rw [decEffect _ _ _ _ r1.live, next]
  have p3 : Walk base stop [idle base 34 2] a2 t := by
    apply stepLocal (i := 34) (by decide) r2 rfl
      (ins := ⟨.jmp (.rel (-36)), 2⟩) rfl rfl
    have next : address a2.rip 2 + (-36 : Val) = site base 23 := localPC base 34 23 2 (-36) (by decide)
    have safe : canonical (address a2.rip 2 + (-36 : Val)) = true := by
      rw [next]
      exact siteCanonical h ⟨23, by decide⟩
    rw [jumpEffect _ _ _ r2.live safe, next]
  have prev : t.regs.rcx = BitVec.ofNat 64 n := by
    have unchanged : a1.regs.rcx = a.regs.rcx := rfl
    simp only [t, a2, decAt, Cpu.setRip, Cpu.setFlags, Cpu.setReg, Cpu.getReg, Regs.get, Regs.set,
      unchanged, count, Flags.subResult, Value.trunc, Value.writeView, Size.mask]
    apply BitVec.eq_of_toNat_eq
    simp only [Bool.false_eq_true, if_false]
    change (((BitVec.ofNat 64 (n+1) &&& 4294967295#64) - 1#64) &&&
      4294967295#64 &&& 4294967295#64).toNat = _
    simp only [BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_ofNat]
    simp only [show 4294967295 % 2^64 = 2^32-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    rw [Nat.mod_eq_of_lt (by omega : n+1 < 2^64), Nat.mod_eq_of_lt (by omega : n+1 < 2^32)]
    omega
  have keep : Kept a t [.rcx, .rbx] := by
    intro r no
    cases r <;> first | rfl | exact False.elim (no (by simp))
  exact ⟨t, p1.append (p2.append p3), ⟨r2.loaded, r2.live, r2.apart⟩, rfl, rfl, prev, rfl, keep,
    keepControlled keep (by simp) rfl rfl rfl⟩

end Quic.CryptoUnacked.X86_64
