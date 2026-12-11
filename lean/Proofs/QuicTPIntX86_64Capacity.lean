import Expected.QuicTPIntX86_64Capacity
import Proofs.QuicTPIntX86_64Bridge
import Expected.QuicTPIntX86_64PublicationTrace

namespace Quic.TPInt.X86_64

open X86

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private theorem advance (base : Val) (i j : Nat) :
    address base i + BitVec.ofNat 64 j = address base (i+j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem carry (a b : Val) (f : Flags) :
    (Flags.sub .q a b f).cf = decide (a.toNat < b.toNat) := by
  have masked (x : Val) : x.toNat &&& 18446744073709551615 = x.toNat := by
    change x.toNat &&& (2 ^ 64 - 1) = x.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]
  simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval, Size.mask, masked]

private theorem capacity_runs :
  ∀ (base : Val) (s : Cpu),
    s.rip = address base 262 →
    s.ms = none →
    memoryImage base s.mem = bytes →
    canonical (address base 303) = true →
    ∃ t, Fetched base s (capacityPCs base) t ∧ AddressFetched base s (capacityEvents base) t ∧
      t.rip = address base (if s.regs.r14.toNat < (stagedLength s).toNat then 303 else 286) ∧
      t.ms = none ∧ t.mem = s.mem ∧ t.flags.df = s.flags.df ∧
      t.regs = {s.regs with rax := 1, rdx := stagedLength s, rsi := s.regs.rsp+32} := by
  intro base s pc live image canon
  let start := s.regs.rsp+32
  let len := stagedLength s
  let a := {s with regs := {s.regs with rax := s.regs.rdi}, rip := address base 265}
  let b := {a with regs := {a.regs with rsi := start}, rip := address base 270}
  let c := {b with regs := {b.regs with rdx := s.regs.rdi}, rip := address base 273}
  let d := {c with
    flags := Flags.sub .q s.regs.rdi start s.flags
    regs := {c.regs with rdx := len}
    rip := address base 276}
  let e := {d with regs := {d.regs with rax := 1}, rip := address base 281}
  let f := {e with flags := Flags.sub .q s.regs.r14 len e.flags, rip := address base 284}
  let t := {f with rip := address base (if s.regs.r14.toNat < len.toNat then 303 else 286)}
  have mask (w : Val) : w &&& Size.mask .q = w := BitVec.and_allOnes
  have ex0 : step ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ s = a := by
    rw [moveRegQ s _ _ live, pc, advance]
    rfl
  have ex1 : step ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ a = b := by
    have k : a.rip+5#64 = address base 270 := advance base 265 5
    simp [step, Cpu.stopped, live, Ea.offset, Regs.get, Regs.set, Cpu.setReg, Cpu.setRip, Value.writeView,
      k, a, b, start]
  have ex2 : step ⟨.mov .q (.reg .rdx) (.reg .rax), 3⟩ b = c := by
    rw [moveRegQ b _ _ live]
    have k : b.rip+3#64 = address base 273 := advance base 270 3
    rw [k]
    rfl
  have ex3 : step ⟨.bin .sub .q (.reg .rdx) (.reg .rsi), 3⟩ c = d := by
    have k : c.rip+3#64 = address base 276 := advance base 273 3
    simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.getReg,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get, Regs.set,
      Value.writeView, Value.trunc, mask, Flags.subResult, k, a, b, c, d, len, start, stagedLength]
  have ex4 : step ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ d = e := by
    have k : d.rip+5#64 = address base 281 := advance base 276 5
    simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView, Value.trunc, k, a, b, c, d, e]
    decide
  have ex5 : step ⟨.bin .cmp .q (.reg .r14) (.reg .rdx), 3⟩ e = f := by
    have k : e.rip+3#64 = address base 284 := advance base 281 3
    simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.getReg,
      Cpu.readOperand, Cpu.setRip, Cpu.setFlags, Regs.get, Value.trunc, mask, k, a, b, c, d, e, f]
  have ex6 : step ⟨.jcc .b 17, 2⟩ f = t := by
    have branch : f.rip+2#64+17#64 = address base 303 := by
      change address base 284+2#64+17#64 = _
      rw [advance,advance]
    have fall : f.rip+2#64 = address base 286 := advance base 284 2
    have cf : f.flags.cf = decide (s.regs.r14.toNat < len.toNat) := carry _ _ _
    have on : f.ms = none := live
    by_cases room : s.regs.r14.toNat < len.toNat
    · simp [step, Cpu.stopped, on, Cc.eval, cf, room, branch, Cpu.setRipChecked, Cpu.setRip, canon, t, live]
    · simp [step, Cpu.stopped, on, Cc.eval, cf, room, fall, Cpu.setRip, t, live]
  have run :=
    observed_next base s a t _ 262 live pc image (by decide) (by decide +kernel) ex0 <|
    observed_next base a b t _ 265 live rfl image (by decide) (by decide +kernel) ex1 <|
    observed_next base b c t _ 270 live rfl image (by decide) (by decide +kernel) ex2 <|
    observed_next base c d t _ 273 live rfl image (by decide) (by decide +kernel) ex3 <|
    observed_next base d e t _ 276 live rfl image (by decide) (by decide +kernel) ex4 <|
    observed_next base e f t _ 281 live rfl image (by decide) (by decide +kernel) ex5 <|
    observed_next base f t t _ 284 live rfl image (by decide) (by decide +kernel) ex6 ⟨.done t,.done t⟩
  refine ⟨t,run.1,?_,rfl,live,rfl,rfl,rfl⟩
  simpa [observeWrapper,capacityEvents,capacityPCs,pc,a,b,c,d,e,f] using run.2

theorem capacity_equal : CapacityExpected := by
  intro base s pc live image canon
  obtain ⟨t,run,_,facts⟩ := capacity_runs base s pc live image canon
  exact ⟨t,run,facts⟩

theorem capacity_trace_equal : CapacityTraceExpected := by
  intro base s pc live image canon
  obtain ⟨t,run,events,_⟩ := capacity_runs base s pc live image canon
  exact ⟨t,run,events⟩

end Quic.TPInt.X86_64
