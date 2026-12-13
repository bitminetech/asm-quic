import Proofs.QuicStreamReadX86Copy

namespace Quic.StreamRead.X86_64

open X86 Quic.Baseline Quic.Put24.Contract
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def compareSkip (base : Address) (s : Cpu) : Cpu :=
  setFlags base 46 s (Flags.sub .q s.regs.r10 s.regs.rdx s.flags)

def wholeSkip (base : Address) (s : Cpu) : Cpu :=
  sub base 62 (toSite base 61 (compareSkip base s)) .r10 s.regs.rdx

def compareRequest (base : Address) (s : Cpu) : Cpu :=
  testWord base 48 (toSite base 47 (compareSkip base s)) s.regs.r9 s.regs.r9

def withinSkip (base : Address) (s : Cpu) : Cpu :=
  add base 50 (toSite base 49 (compareRequest base s)) .rax s.regs.r10

def afterSelect (base : Address) (s : Cpu) : Cpu :=
  if s.regs.rdx ≤ s.regs.r10 then toSite base 29 (wholeSkip base s)
  else if s.regs.r9 = 0 then toSite base 29 (compareRequest base s)
  else sub base 51 (withinSkip base s) .rdx s.regs.r10

def selectTrace (base : Address) (s : Cpu) : List Access :=
  [idle base 45 3, idle base 46 2] ++
  if s.regs.rdx ≤ s.regs.r10 then [idle base 61 3, idle base 62 2]
  else [idle base 47 3, idle base 48 2] ++
    if s.regs.r9 = 0 then [] else [idle base 49 3, idle base 50 3]

theorem selectWalk {base stop : Address} {s : State}
    (ready : Ready base stop s) (pc : s.cpu.rip = site base 45) :
    Walk base stop (selectTrace base s.cpu) s {s with cpu := afterSelect base s.cpu} := by
  let compared := {s with cpu := compareSkip base s.cpu}
  have rcomp : Ready base stop compared := ready.replaceCpu _ rfl ready.live
  have w45 : Walk base stop [idle base 45 3] s compared :=
    stepCmpQ (i := 45) (by decide) .r10 .rdx 3 rfl ready pc (by decide)
  have c46 : Cc.eval .ae compared.cpu.flags = decide (s.cpu.regs.rdx ≤ s.cpu.regs.r10) := by
    change (!(Flags.sub .q s.cpu.regs.r10 s.cpu.regs.rdx _).cf) = _
    rw [belowQ]
    apply Bool.eq_iff_iff.mpr
    simp [BitVec.le_def, BitVec.lt_def]
  have w46 := stepChoose (i := 46) (j := 61) (by decide) (by decide) .ae 42 2
    rfl rcomp rfl (by decide) (by decide) _ c46
  unfold selectTrace afterSelect
  by_cases whole : s.cpu.regs.rdx ≤ s.cpu.regs.r10
  · simp only [if_pos whole] at w46 ⊢
    let skip := {s with cpu := toSite base 61 compared.cpu}
    let after := {s with cpu := wholeSkip base s.cpu}
    have rskip : Ready base stop skip := ready.replaceCpu _ rfl ready.live
    have rafter : Ready base stop after := ready.replaceCpu _ rfl ready.live
    have w61 : Walk base stop [idle base 61 3] skip after := by
      have w := stepSubQ (i := 61) (by decide) .r10 (.reg .rdx) 3
        rfl rfl rfl rskip rfl (by decide)
      rw [regQ] at w
      exact w
    have w62 := stepJump (i := 62) (j := 29) (by decide) (by decide) (-103) 2
      rfl rafter rfl (by decide)
    exact w45.append (w46.append (w61.append w62))
  simp only [if_neg whole] at w46 ⊢
  let selection := {s with cpu := toSite base 47 compared.cpu}
  let tested := {s with cpu := compareRequest base s.cpu}
  have rsel : Ready base stop selection := ready.replaceCpu _ rfl ready.live
  have rtest : Ready base stop tested := ready.replaceCpu _ rfl ready.live
  have w47 : Walk base stop [idle base 47 3] selection tested := by
    have w := stepTestQ (i := 47) (by decide) .r9 (.reg .r9) 3
      rfl rfl rfl rsel rfl (by decide)
    rw [regQ] at w
    exact w
  have c48 : Cc.eval .e tested.cpu.flags = decide (s.cpu.regs.r9 = 0) := by
    change (Flags.logic .q (s.cpu.regs.r9 &&& s.cpu.regs.r9) _ _).zf = _
    rw [logicalZero]
    apply Bool.eq_iff_iff.mpr
    simp [beq_iff_eq]
  have w48 := stepChoose (i := 48) (j := 29) (by decide) (by decide) .e (-61) 2
    rfl rtest rfl (by decide) (by decide) _ c48
  by_cases count : s.cpu.regs.r9 = 0
  · simp only [if_pos count] at w48 ⊢
    exact w45.append (w46.append (w47.append w48))
  simp only [if_neg count] at w48 ⊢
  let selected := {s with cpu := toSite base 49 tested.cpu}
  let start := {s with cpu := withinSkip base s.cpu}
  have rp : Ready base stop selected := ready.replaceCpu _ rfl ready.live
  have rs : Ready base stop start := ready.replaceCpu _ rfl ready.live
  have w49 : Walk base stop [idle base 49 3] selected start := by
    have w := stepAddQ (i := 49) (by decide) .rax (.reg .r10) 3
      rfl rfl rfl rp rfl (by decide)
    rw [regQ] at w
    exact w
  have w50 : Walk base stop [idle base 50 3] start
      {s with cpu := sub base 51 start.cpu .rdx s.cpu.regs.r10} := by
    have w := stepSubQ (i := 50) (by decide) .rdx (.reg .r10) 3
      rfl rfl rfl rs rfl (by decide)
    rw [regQ] at w
    exact w
  exact w45.append (w46.append (w47.append (w48.append (w49.append w50))))

theorem clearSkipWalk {base stop : Address} {s : State}
    (ready : Ready base stop s) (pc : s.cpu.rip = site base 59) :
    Walk base stop [idle base 59 3, idle base 60 2] s
      {s with cpu := toSite base 29 (xorZero base 60 s.cpu .r10)} := by
  let cleared := {s with cpu := xorZero base 60 s.cpu .r10}
  have r : Ready base stop cleared := ready.replaceCpu _ rfl ready.live
  exact (stepXorZero (i := 59) (by decide) .r10 3 rfl ready pc (by decide)).append
    (stepJump (i := 60) (j := 29) (by decide) (by decide) (-98) 2 rfl r rfl (by decide))

def terminalTest (base : Address) (s : Cpu) : Cpu :=
  testWord base 64 s s.regs.rdi s.regs.rdi

theorem nullTerminalWalk {base stop : Address} {s : State}
    (ready : Ready base stop s) (pc : s.cpu.rip = site base 63) :
    Walk base stop [idle base 63 3, idle base 64 2] s
      {s with cpu := toSite base (if s.cpu.regs.rdi = 0 then 69 else 65) (terminalTest base s.cpu)} := by
  let tested := {s with cpu := terminalTest base s.cpu}
  have r : Ready base stop tested := ready.replaceCpu _ rfl ready.live
  have w63 : Walk base stop [idle base 63 3] s tested := by
    have w := stepTestQ (i := 63) (by decide) .rdi (.reg .rdi) 3
      rfl rfl rfl ready pc (by decide)
    rw [regQ] at w
    simpa only [observe, pc] using w
  have c64 : Cc.eval .e tested.cpu.flags = decide (s.cpu.regs.rdi = 0) := by
    change (Flags.logic .q (s.cpu.regs.rdi &&& s.cpu.regs.rdi) _ _).zf = _
    rw [logicalZero]
    apply Bool.eq_iff_iff.mpr
    simp [beq_iff_eq]
  exact w63.append (stepChoose (i := 64) (j := 69) (by decide) (by decide) .e 12 2
    rfl r rfl (by decide) (by decide) _ c64)

end Quic.StreamRead.X86_64
