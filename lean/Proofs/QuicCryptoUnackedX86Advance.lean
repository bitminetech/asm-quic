import Proofs.QuicCryptoUnackedX86Control

namespace Quic.CryptoUnacked.X86_64

open X86 Baseline
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

def recordAdvanceTrace (base : Address) : List Access :=
  [idle base 35 7, idle base 36 3, idle base 37 4, idle base 38 3, idle base 39 2]

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

private theorem addImmEffect (s : Cpu) (d : GPR) (v : Val) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg d) (.imm v), n⟩ s = addAt s d v (address s.rip n) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Flags.addResult, Value.writeView, Value.trunc, Size.mask, allOnes, addAt, flagsAt, set, address]

theorem nextPointer {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {a : Cpu} (ready : Ready l.actualEntry (returnPC l) a)
    (here : a.rip = site l.actualEntry 35)
    {j : Nat} (row : j < s.layout.count)
    (cursor : a.regs.rdi = s.layout.slot j)
    (ring : a.regs.rsi = s.layout.ring)
    (last : a.regs.r11 = address s.layout.ring (recordSize * s.layout.capacity)) :
    ∃ t, Walk l.actualEntry (returnPC l) (recordAdvanceTrace l.actualEntry |>.take 3) a t ∧
      Ready l.actualEntry (returnPC l) t ∧ t.rip = site l.actualEntry 38 ∧
      t.mem = a.mem ∧ t.regs.rdi = s.layout.slot (j+1) ∧ Kept a t [.rdi] ∧ controlled a t := by
  let base := l.actualEntry
  let stop := returnPC l
  let a1 := addAt a .rdi 128 (site base 36)
  let a2 := flagsAt a1 (Flags.sub .q a1.regs.rdi a1.regs.r11 a1.flags) (site base 37)
  let t := set a2 .rdi (s.layout.slot (j+1)) (site base 38)
  have r1 := readyAdd ready .rdi 128 (site base 36)
  have r2 : Ready base stop a2 := ⟨r1.loaded, r1.live, r1.apart⟩
  have p1 : Walk base stop [idle base 35 7] a a1 := by
    apply stepLocal (i := 35) (by decide) ready here
      (ins := ⟨.bin .add .q (.reg .rdi) (.imm 128), 7⟩) rfl
    · simp [observe, idle, here, base]
    · have next : address a.rip 7 = site base 36 := here.trans rfl ▸ address_add base 132 7
      rw [addImmEffect _ _ _ _ ready.live, next]
  have p2 : Walk base stop [idle base 36 3] a1 a2 := by
    apply stepLocal (i := 36) (by decide) r1 rfl
      (ins := ⟨.bin .cmp .q (.reg .rdi) (.reg .r11), 3⟩) rfl rfl
    rw [cmpQ _ _ _ _ r1.live]
    exact congrArg (flagsAt a1 _) (address_add base 139 3)
  have p3 : Walk base stop [idle base 37 4] a2 t := by
    apply stepLocal (i := 37) (by decide) r2 rfl
      (ins := ⟨.cmov .e .q .rdi (.reg .rsi), 4⟩) rfl rfl
    rw [cmovQ _ _ _ _ _ r2.live]
    have here1 : a1.regs.rdi = address (s.layout.slot j) recordSize := by
      change a.regs.rdi + 128#64 = _
      rw [cursor]
      rfl
    have eq : a2.flags.zf = (a1.regs.rdi == a1.regs.r11) := equalQ _ _ _
    have hi : a1.regs.r11 = a.regs.r11 := rfl
    have rs : a2.regs.get .rsi = a.regs.rsi := rfl
    have rd : a2.regs.get .rdi = a1.regs.rdi := rfl
    have next : address a2.rip 4 = site base 38 := address_add base 142 4
    rw [next, show Cc.e.eval a2.flags = a2.flags.zf by rfl, eq, hi, last, rs, ring, rd, here1]
    simp only [beq_iff_eq]
    rw [slot_successor h.wellFormed row]
  have keep : Kept a t [.rdi] := by
    intro d no
    cases d <;> simp_all [t, a2, a1, set, flagsAt, addAt, Regs.get, Regs.set]
  exact ⟨t, p1.append (p2.append p3), readySet r2 .., rfl, rfl, rfl, keep,
    keepControlled keep (by simp) rfl rfl rfl⟩

theorem nextRecord {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {a : Cpu} (ready : Ready l.actualEntry (returnPC l) a)
    (here : a.rip = site l.actualEntry 38)
    {remaining : Nat} (range : remaining + 1 ≤ s.layout.count)
    (count : a.regs.r10 = .ofNat 64 (remaining + 1)) :
    ∃ t, Walk l.actualEntry (returnPC l) (recordAdvanceTrace l.actualEntry |>.drop 3) a t ∧
      Ready l.actualEntry (returnPC l) t ∧
      t.rip = site l.actualEntry (if remaining = 0 then 40 else 17) ∧
      t.mem = a.mem ∧ t.regs.r10 = .ofNat 64 remaining ∧ Kept a t [.r10] ∧ controlled a t := by
  let base := l.actualEntry
  let stop := returnPC l
  let a1 := subOne a .r10 (site base 39)
  let t := {a1 with rip := site base (if remaining = 0 then 40 else 17)}
  have r1 : Ready base stop a1 := ⟨ready.loaded, ready.live, ready.apart⟩
  have p1 : Walk base stop [idle base 38 3] a a1 := by
    apply stepLocal (i := 38) (by decide) ready here
      (ins := ⟨.un .dec .q (.reg .r10), 3⟩) rfl
    · simp [observe, idle, here, base]
    · have next : address a.rip 3 = site base 39 := here.trans rfl ▸ address_add base 146 3
      rw [decQ _ _ _ ready.live, next]
  have less : remaining < 2^64 := by
    have hc := h.wellFormed.countInRange
    have hm := h.wellFormed.capacityLimit
    omega
  have prev : a.regs.r10 - 1#64 = .ofNat 64 remaining := by
    rw [count, BitVec.ofNat_add]
    bv_omega
  have q : a1.flags.zf = decide (remaining = 0) := by
    rw [show a1.flags = Flags.dec .q a.regs.r10 a.flags by rfl, decZero]
    change (a.regs.r10 - 1#64 == 0#64) = _
    rw [prev]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    rw [BitVec.toNat_eq]
    simp [Nat.mod_eq_of_lt less]
  have p2 : Walk base stop [idle base 39 2] a1 t := by
    have branch := stepBranch (i := 39) (j := 17) (k := 40) (by decide) .ne (-75) 2 rfl
      r1 rfl (address_add base 149 2) (localPC base 39 17 2 (-75) (by decide))
      (siteCanonical h ⟨17, by decide⟩)
    by_cases zero : remaining = 0
    · simpa [Cc.eval, q, zero, t] using branch
    · simpa [Cc.eval, q, zero, t] using branch
  have keep : Kept a t [.r10] := by
    intro d no
    cases d <;> simp_all [t, a1, subOne, set, flagsAt, Regs.get, Regs.set]
  exact ⟨t, p1.append p2, ⟨r1.loaded, r1.live, r1.apart⟩, rfl, rfl, prev, keep,
    keepControlled keep (by simp) rfl rfl rfl⟩

end Quic.CryptoUnacked.X86_64
