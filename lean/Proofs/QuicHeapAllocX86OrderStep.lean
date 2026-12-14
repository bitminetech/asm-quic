import Proofs.QuicHeapAllocX86Sizing

namespace Quic.HeapAlloc.X86_64
open X86 Registered

set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false

def incAt (s : Cpu) (r : GPR) (v pc : Val) : Cpu :=
  {move s r (v + 1) pc with flags := Flags.inc .q v s.flags}

theorem effectInc (s : Cpu) (r : GPR) (live : s.ms = none) :
    step ⟨.un .inc .q (.reg r), 3⟩ s = incAt s r (s.regs.get r) (s.rip + 3) := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [move, incAt, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Value.writeView, Value.trunc, Size.mask, full, Flags.addResult]

theorem effectJump (s : Cpu) (delta target : Val) (live : s.ms = none)
    (pc : s.rip + 2#64 + delta = target) (canon : canonical target = true) :
    step ⟨.jmp (.rel delta), 2⟩ s = {s with rip := target} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, pc, canon]

def sizingCheck (base : Val) (s : Cpu) : Cpu :=
  compare s s.regs.r10 s.regs.rsi (addr base 41)

def sizingPass (base : Val) (s : Cpu) : Cpu :=
  {sizingCheck base s with rip := addr base 51}

def sizingRepeat (base : Val) (s : Cpu) : Cpu :=
  let atAdd := {sizingCheck base s with rip := addr base 43}
  let atInc := addAt atAdd .r10 s.regs.r10 s.regs.r10 (addr base 46)
  let atJump := incAt atInc .rcx s.regs.rcx (addr base 49)
  {atJump with rip := addr base 38}

def checkTrace (base : Val) : List Event :=
  [⟨addr base 38, 3, none⟩, ⟨addr base 41, 2, none⟩]

def repeatTrace (base : Val) : List Event :=
  checkTrace base ++ [⟨addr base 43, 3, none⟩, ⟨addr base 46, 3, none⟩,
    ⟨addr base 49, 2, none⟩]

theorem pass_steps {base : Val} {s : Cpu} (img : HasImage base s.mem)
    (live : s.ms = none) (pc : s.rip = addr base 38)
    (canon : canonical (addr base 51) = true)
    (fits : s.regs.rsi.toNat ≤ s.regs.r10.toNat) :
    Steps base (checkTrace base) s (sizingPass base s) := by
  let mid := sizingCheck base s
  change Steps base [observe base 38 s, observe base 41 mid] s _
  refine nextAt 38 ⟨.bin .cmp .q (.reg .r10) (.reg .rsi), 3⟩
    (by decide) img live pc (by decide) (by decide +kernel) (u := mid) ?_ ?_
  · rw [effectCmp _ _ _ live, pc]
    exact congrArg (compare s s.regs.r10 s.regs.rsi) (addr_add base 38 3)
  refine nextAt 41 ⟨.jcc .ae 8, 2⟩ (by decide) img live rfl (by decide) (by decide +kernel) ?_ (.nil _)
  have cond : Cc.eval .ae mid.flags = true := (conditionAE _ _ _).trans (decide_eq_true fits)
  have target : mid.rip + 2#64 + 8 = addr base 51 := by
    change addr base 41 + BitVec.ofNat 64 2 + BitVec.ofNat 64 8 = _
    rw [addr_add, addr_add]
  rw [effectTake mid .ae 8 2 live cond (by rwa [target]), target]
  rfl

theorem repeat_steps {base : Val} {s : Cpu} (img : HasImage base s.mem)
    (live : s.ms = none) (pc : s.rip = addr base 38)
    (canon : canonical (addr base 38) = true)
    (short : s.regs.r10.toNat < s.regs.rsi.toNat) :
    Steps base (repeatTrace base) s (sizingRepeat base s) := by
  let mid := sizingCheck base s
  let x := {mid with rip := addr base 43}
  let y := addAt x .r10 s.regs.r10 s.regs.r10 (addr base 46)
  let z := incAt y .rcx s.regs.rcx (addr base 49)
  change Steps base [observe base 38 s, observe base 41 mid, observe base 43 x,
    observe base 46 y, observe base 49 z] s _
  refine nextAt 38 ⟨.bin .cmp .q (.reg .r10) (.reg .rsi), 3⟩
    (by decide) img live pc (by decide) (by decide +kernel) (u := mid) ?_ ?_
  · rw [effectCmp _ _ _ live, pc]
    exact congrArg (compare s s.regs.r10 s.regs.rsi) (addr_add base 38 3)
  refine nextAt 41 ⟨.jcc .ae 8, 2⟩ (by decide) img live rfl (by decide) (by decide +kernel)
    (u := x) ?_ ?_
  · have cond : Cc.eval .ae mid.flags = false :=
      (conditionAE _ _ _).trans (decide_eq_false (Nat.not_le_of_gt short))
    rw [effectSkip mid .ae 8 2 live cond]
    exact congrArg (fun pc => {mid with rip := pc}) (addr_add base 41 2)
  refine nextAt 43 ⟨.bin .add .q (.reg .r10) (.reg .r10), 3⟩
    (by decide) img live rfl (by decide) (by decide +kernel) (u := y) ?_ ?_
  · rw [addReg x .r10 .r10 live]
    exact congrArg (addAt x .r10 s.regs.r10 s.regs.r10) (addr_add base 43 3)
  refine nextAt 46 ⟨.un .inc .q (.reg .rcx), 3⟩ (by decide) img live rfl (by decide)
    (by decide +kernel) (u := z) ?_ ?_
  · rw [effectInc y .rcx live]
    exact congrArg (incAt y .rcx s.regs.rcx) (addr_add base 46 3)
  refine nextAt 49 ⟨.jmp (.rel (-13)), 2⟩ (by decide) img live rfl (by decide)
    (by decide +kernel) ?_ (.nil _)
  exact effectJump z (-13#64) (addr base 38) live (by
    change (base + 49#64) + 2#64 + (-13#64) = base + 38#64
    bv_omega) canon

end Quic.HeapAlloc.X86_64
