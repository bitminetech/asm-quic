import Proofs.QuicCryptoUnackedX86FrameHead

namespace Quic.CryptoUnacked.X86_64

open X86 Baseline
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

theorem flagZero (s : Cpu) (a : BitVec 8) :
    (Flags.logic .b (Value.trunc .b (a.setWidth 64 &&& 1#64)) s.undefBit.1 s.flags).zf =
      !(a.getLsbD 0) := by
  have bit : (a.toNat % 2 = 1) ↔ (a.getLsbD 0 = true) := by
    rw [BitVec.getLsbD, Nat.testBit_zero]
    simp
  have masked : (a.setWidth 64 &&& 1#64 &&& 255#64 &&& 255#64 = 0#64) ↔
      a.toNat % 2 = 0 := by
    rw [BitVec.toNat_eq]
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    change a.toNat % 2^64 &&& 1 &&& 255 &&& 255 = 0 ↔ _
    rw [Nat.mod_eq_of_lt (by have := a.isLt; omega : a.toNat < 2^64),
      show 1 = 2^1-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    have m : a.toNat % 2 = 0 ∨ a.toNat % 2 = 1 := by omega
    rcases m with m | m <;> simp [m]
  cases low : a.getLsbD 0 <;>
    simp [Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, low, masked]
  · have notOne : a.toNat % 2 ≠ 1 := by intro one; rw [low] at bit; exact Bool.noConfusion (bit.mp one)
    omega
  · have one := bit.mpr low
    omega


theorem recordLive {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {a : Cpu} (ready : Ready l.actualEntry (returnPC l) a)
    (here : a.rip = site l.actualEntry 17) (mem : a.mem = savedMemory s.machine)
    {j : Nat} (row : j < s.layout.count) (ptr : a.regs.rdi = s.layout.slot j) :
    let b := s.layout
    ∃ t, Walk l.actualEntry (returnPC l)
      [readAt l.actualEntry 17 4 (address (b.slot j) flagsOffset) 1, idle l.actualEntry 18 2] a t ∧
      Ready l.actualEntry (returnPC l) t ∧
      t.rip = site l.actualEntry (if (b.record s.slots j).live then 19 else 35) ∧
      t.mem = a.mem ∧ t.regs = a.regs ∧ controlled a t := by
  let b := s.layout
  let base := l.actualEntry
  let stop := returnPC l
  let addr := address (b.slot j) flagsOffset
  let a1 := tested a .b (.mem {base := some .rdi, disp := 19}) (.imm 1) (site base 18)
  let t := {a1 with rip := site base (if (b.record s.slots j).live then 19 else 35)}
  have r1 : Ready base stop a1 := ⟨ready.loaded, ready.live, ready.apart⟩
  have arg : a.regs.rdi + 19#64 = addr := by rw [ptr]; rfl
  have p1 : Walk base stop [readAt base 17 4 addr 1] a a1 := by
    apply stepLocal (i := 17) (by decide) ready here
      (ins := ⟨.bin .test .b (.mem {base := some .rdi, disp := 19}) (.imm 1), 4⟩) rfl
    · simp [observe, Ea.addr, Ea.offset, Regs.get, arg, here, readAt, base]
    · rw [testEffect _ _ _ _ _ ready.live rfl rfl]
      have next : address a.rip 4 = site base 18 := here ▸ address_add base 76 4
      rw [next]
  have value : (a.mem.read addr).getLsbD 0 = (b.record s.slots j).live := by
    have loc : fits b.stateRegion addr 1 := fit_slot h.wellFormed row (by decide) (by decide)
    rw [mem, savedFrame h (r := b.stateRegion) (by simp [b]) (Fits.contains loc (by decide))]
    exact h.layout.live j row
  have z : a1.flags.zf = !(b.record s.slots j).live := by
    unfold a1 tested flagsAt
    rw [memoryByte a .rdi 19 (site base 18)]
    change (Flags.logic .b (Value.trunc .b ((a.mem.read (a.regs.rdi + 19#64)).setWidth 64 &&&
      1#64)) a.undefBit.1 a.flags).zf = _
    rw [arg, flagZero, value]
  have p2 : Walk base stop [idle base 18 2] a1 t := by
    have step := stepBranch (i := 18) (j := 35) (k := 19) (by decide) .e 50 2 rfl
      r1 rfl (address_add base 80 2) (localPC base 18 35 2 50 (by decide))
      (siteCanonical h ⟨35, by decide⟩)
    cases live : (b.record s.slots j).live <;> simpa [Cc.eval, z, live, t] using step
  exact ⟨t, p1.append p2, ⟨r1.loaded, r1.live, r1.apart⟩, rfl, rfl, rfl,
    ⟨rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl,
      testedDF a .b (.mem {base := some .rdi, disp := 19}) (.imm 1) (site base 18),
      testedOracle a .b (.mem {base := some .rdi, disp := 19}) (.imm 1) (site base 18), rfl⟩⟩


theorem recordSpace {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {a : Cpu} (ready : Ready l.actualEntry (returnPC l) a)
    (here : a.rip = site l.actualEntry 19) (mem : a.mem = savedMemory s.machine)
    {j : Nat} (row : j < s.layout.count) (ptr : a.regs.rdi = s.layout.slot j)
    (live : (s.layout.record s.slots j).live = true)
    (space : a.regs.r8 = s.layout.space.toBitVec.setWidth 64) :
    let b := s.layout
    ∃ t, Walk l.actualEntry (returnPC l)
      [readAt l.actualEntry 19 4 (address (b.slot j) spaceOffset) 1, idle l.actualEntry 20 2] a t ∧
      Ready l.actualEntry (returnPC l) t ∧
      t.rip = site l.actualEntry (if (b.record s.slots j).space = b.space then 21 else 35) ∧
      t.mem = a.mem ∧ t.regs = a.regs ∧ controlled a t := by
  let b := s.layout
  let base := l.actualEntry
  let stop := returnPC l
  let packet := b.record s.slots j
  let addr := address (b.slot j) spaceOffset
  let a1 := flagsAt a (Flags.sub .b (packet.space.toBitVec.setWidth 64)
    (b.space.toBitVec.setWidth 64) a.flags) (site base 20)
  let t := {a1 with rip := site base (if packet.space = b.space then 21 else 35)}
  have r1 : Ready base stop a1 := ⟨ready.loaded, ready.live, ready.apart⟩
  have arg : a.regs.rdi + 18#64 = addr := by rw [ptr]; rfl
  have byte : a.mem.read addr = packet.space.toBitVec := by
    have loc : fits b.stateRegion addr 1 := fit_slot h.wellFormed row (by decide) (by decide)
    rw [mem, savedFrame h (r := b.stateRegion) (by simp [b]) (Fits.contains loc (by decide))]
    exact h.layout.recordSpace j row live
  have p1 : Walk base stop [readAt base 19 4 addr 1] a a1 := by
    apply stepLocal (i := 19) (by decide) ready here
      (ins := ⟨.bin .cmp .b (.mem {base := some .rdi, disp := 18}) (.reg .r8), 4⟩) rfl
    · simp [observe, Ea.addr, Ea.offset, Regs.get, arg, here, readAt, base]
    · rw [cmpEffect _ _ _ _ _ ready.live rfl rfl]
      have next : address a.rip 4 = site base 20 := here ▸ address_add base 82 4
      rw [next]
      dsimp only
      rw [memoryByte a .rdi 18 (site base 20)]
      have lhs : a.regs.get .rdi + 18 = addr := arg
      rw [lhs, byte]
      have rhs : a.readOperand .b (site base 20) (.reg .r8) = b.space.toBitVec.setWidth 64 := by
        change (a.regs.r8 &&& 255#64) = _
        rw [space, trimByte]
        simp [b]
      rw [rhs]
  have z : a1.flags.zf = decide (packet.space = b.space) := by
    change (Flags.sub .b (packet.space.toBitVec.setWidth 64) (b.space.toBitVec.setWidth 64)
      a.flags).zf = _
    rw [compareByteZero]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun eq => UInt8.eq_of_toBitVec_eq eq, fun eq => eq ▸ rfl⟩
  have p2 : Walk base stop [idle base 20 2] a1 t := by
    have jump := stepBranch (i := 20) (j := 35) (k := 21) (by decide) .ne 44 2 rfl
      r1 rfl (address_add base 86 2) (localPC base 20 35 2 44 (by decide))
      (siteCanonical h ⟨35, by decide⟩)
    by_cases same : packet.space = b.space <;> simpa [Cc.eval, z, same, t] using jump
  exact ⟨t, p1.append p2, ⟨r1.loaded, r1.live, r1.apart⟩, rfl, rfl, rfl,
    ⟨rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, rfl, rfl, rfl⟩⟩

end Quic.CryptoUnacked.X86_64
