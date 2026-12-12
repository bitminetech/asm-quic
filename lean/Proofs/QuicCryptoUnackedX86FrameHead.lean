import Proofs.QuicCryptoUnackedX86Advance

namespace Quic.CryptoUnacked.X86_64

open X86 Baseline
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def tested (s : Cpu) (sz : Size) (a b : Operand) (pc : Address) : Cpu :=
  let af := s.undefBit.1
  let after := s.undefBit.2
  flagsAt after (Flags.logic sz
    (Value.trunc sz (s.readOperand sz pc a &&& s.readOperand sz pc b)) af s.flags) pc

theorem testEffect (s : Cpu) (sz : Size) (a b : Operand) (n : Nat)
    (live : s.ms = none) (valid : (Op.bin .test sz a b).lockIllegal = false)
    (form : wellFormed2 a b = true) :
    step ⟨.bin .test sz a b, n⟩ s = tested s sz a b (address s.rip n) := by
  simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false,
    valid, form, Bool.not_true]
  cases s
  rfl

theorem testedDF (s : Cpu) (sz : Size) (a b : Operand) (pc : Address) :
    (tested s sz a b pc).flags.df = s.flags.df := rfl

theorem testedOracle (s : Cpu) (sz : Size) (a b : Operand) (pc : Address) :
    (tested s sz a b pc).oracle.bits = s.oracle.bits := rfl

def frameHeadTrace (base : Address) : List Access := [idle base 23 2, idle base 24 2]

theorem frameGuard {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {a : Cpu} (ready : Ready l.actualEntry (returnPC l) a) (here : a.rip = site l.actualEntry 23)
    {n : Nat} (bounded : n ≤ 6) (count : a.regs.rcx = BitVec.ofNat 64 n) :
    ∃ t, Walk l.actualEntry (returnPC l) (frameHeadTrace l.actualEntry) a t ∧
      Ready l.actualEntry (returnPC l) t ∧ t.rip = site l.actualEntry (if n = 0 then 35 else 25) ∧
      t.mem = a.mem ∧ t.regs = a.regs ∧ controlled a t := by
  let base := l.actualEntry
  let stop := returnPC l
  let a1 := tested a .d (.reg .rcx) (.reg .rcx) (site base 24)
  let t := {a1 with rip := site base (if n = 0 then 35 else 25)}
  have r1 : Ready base stop a1 := ⟨ready.loaded, ready.live, ready.apart⟩
  have p1 : Walk base stop [idle base 23 2] a a1 := by
    apply stepLocal (i := 23) (by decide) ready here
      (ins := ⟨.bin .test .d (.reg .rcx) (.reg .rcx), 2⟩) rfl
    · simp [observe, idle, here, base]
    · rw [testEffect _ _ _ _ _ ready.live rfl rfl]
      have next : address a.rip 2 = site base 24 := here ▸ address_add base 96 2
      rw [next]
  have z : a1.flags.zf = decide (n = 0) := by
    have reg : a1.regs.rcx = a.regs.rcx := rfl
    change (Flags.logic .d (Value.trunc .d (Value.trunc .d a.regs.rcx &&&
      Value.trunc .d a.regs.rcx)) a.undefBit.1 a.flags).zf = _
    rw [count]
    apply Bool.eq_iff_iff.mpr
    simp [Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask]
    -- The 32-bit test sees the full admitted frame count.
    change ((BitVec.ofNat 64 n) &&& 4294967295#64 &&& 4294967295#64 &&&
      4294967295#64) = 0#64 ↔ n = 0
    rw [BitVec.toNat_eq]
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    change n % 2^64 &&& (2^32-1) &&& (2^32-1) &&& (2^32-1) = 0 ↔ n = 0
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    rw [Nat.mod_eq_of_lt (by omega : n < 2^64), Nat.mod_eq_of_lt (by omega : n < 2^32)]
    simp [Nat.mod_eq_of_lt (by omega : n < 4294967296)]
  have p2 : Walk base stop [idle base 24 2] a1 t := by
    have step := stepBranch (i := 24) (j := 35) (k := 25) (by decide) .e 32 2 rfl
      r1 rfl (address_add base 98 2) (localPC base 24 35 2 32 (by decide))
      (siteCanonical h ⟨35, by decide⟩)
    simpa only [Cc.eval, z, decide_eq_true_eq, t] using step
  exact ⟨t, p1.append p2, ⟨r1.loaded, r1.live, r1.apart⟩, rfl, rfl, rfl,
    ⟨rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl,
      testedDF a .d (.reg .rcx) (.reg .rcx) (site base 24),
      testedOracle a .d (.reg .rcx) (.reg .rcx) (site base 24), rfl⟩⟩

theorem frameKind {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {a : Cpu} (ready : Ready l.actualEntry (returnPC l) a)
    (here : a.rip = site l.actualEntry 25) (mem : a.mem = savedMemory s.machine)
    {p : Address} (ptr : a.regs.rbx = p)
    (fitsState : fits s.layout.stateRegion p 1)
    {kind : UInt8} (encoded : s.machine.mem.read p = kind.toBitVec) :
    ∃ t, Walk l.actualEntry (returnPC l) [readAt l.actualEntry 25 3 p 1, idle l.actualEntry 26 2] a t ∧
      Ready l.actualEntry (returnPC l) t ∧ t.rip = site l.actualEntry (if kind = 1 then 27 else 32) ∧
      t.mem = a.mem ∧ t.regs = a.regs ∧ controlled a t := by
  let base := l.actualEntry
  let stop := returnPC l
  let a1 := flagsAt a (Flags.sub .b (kind.toBitVec.setWidth 64) ((1#8).setWidth 64) a.flags)
    (site base 26)
  let t := {a1 with rip := site base (if kind = 1 then 27 else 32)}
  have r1 : Ready base stop a1 := ⟨ready.loaded, ready.live, ready.apart⟩
  have value : a.mem.read p = kind.toBitVec := by
    rw [mem, savedFrame h (r := s.layout.stateRegion) (by simp) (Fits.contains fitsState (by decide))]
    exact encoded
  have rbx : a.regs.get .rbx = p := ptr
  have p1 : Walk base stop [readAt base 25 3 p 1] a a1 := by
    apply stepLocal (i := 25) (by decide) ready here
      (ins := ⟨.bin .cmp .b (.mem {base := some .rbx}) (.imm 1), 3⟩) rfl
    · simp [observe, Ea.addr, Ea.offset, Regs.get, ptr, here, readAt, base]
    · rw [cmpEffect _ _ _ _ _ ready.live rfl rfl]
      have next : address a.rip 3 = site base 26 := here ▸ address_add base 100 3
      have mval : a.readOperand .b (site base 26) (.mem {base := some .rbx}) = kind.toBitVec.setWidth 64 := by
        calc
          _ = (a.mem.read (a.regs.get .rbx + 0#64)).setWidth 64 := memoryByte a .rbx 0 (site base 26)
          _ = _ := by rw [BitVec.add_zero, rbx, value]
      rw [next]
      dsimp only
      rw [mval]
      rfl
  have z : a1.flags.zf = decide (kind = 1) := by
    change (Flags.sub .b (kind.toBitVec.setWidth 64) ((1#8).setWidth 64) a.flags).zf = _
    rw [compareByteZero]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun eq => UInt8.eq_of_toBitVec_eq eq, fun eq => eq ▸ rfl⟩
  have p2 : Walk base stop [idle base 26 2] a1 t := by
    have next := stepBranch (i := 26) (j := 32) (k := 27) (by decide) .ne 19 2 rfl r1 rfl
      (address_add base 103 2) (localPC base 26 32 2 19 (by decide))
      (siteCanonical h ⟨32, by decide⟩)
    by_cases is : kind = 1 <;> simpa [Cc.eval, z, is, t] using next
  exact ⟨t, p1.append p2, ⟨r1.loaded, r1.live, r1.apart⟩, rfl, rfl, rfl,
    ⟨rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, rfl, rfl, rfl⟩⟩

end Quic.CryptoUnacked.X86_64
