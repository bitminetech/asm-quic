import Proofs.QuicStreamReadX86Steps

namespace Quic.StreamRead.X86_64

open X86 Quic.Baseline Quic.Put24.Contract
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def incrementSource (base : Address) (s : Cpu) : Cpu :=
  add base 54 (copiedOutput base (copiedInput base s)) .rax 1

def incrementDestination (base : Address) (s : Cpu) : Cpu :=
  add base 55 (incrementSource base s) .r8 1

def decrementRequest (base : Address) (s : Cpu) : Cpu :=
  sub base 56 (incrementDestination base s) .r9 1

def decrementPayload (base : Address) (s : Cpu) : Cpu :=
  sub base 58 (toSite base 57 (decrementRequest base s)) .rdx 1

def afterByte (base : Address) (s : Cpu) : Cpu :=
  if s.regs.r9 = 1 then toSite base 59 (decrementRequest base s)
  else toSite base (if s.regs.rdx = 1 then 59 else 51) (decrementPayload base s)

def byteTrace (base : Address) (s : Cpu) : List Access :=
  [readAt base 51 3 s.regs.rax 1, writeAt base 52 3 s.regs.r8,
    idle base 53 4, idle base 54 4, idle base 55 4, idle base 56 2] ++
  if s.regs.r9 = 1 then [] else [idle base 57 4, idle base 58 2]

theorem byteWalk {base stop : Address} {s : State}
    (ready : Ready base stop s) (pc : s.cpu.rip = site base 51)
    (imageAfter : Image base {s with cpu := copiedOutput base (copiedInput base s.cpu)}) :
    Walk base stop (byteTrace base s.cpu) s {s with cpu := afterByte base s.cpu} := by
  let fetched := {s with cpu := copiedInput base s.cpu}
  let stored := {s with cpu := copiedOutput base fetched.cpu}
  have rf : Ready base stop fetched := ready.replaceCpu _ rfl ready.live
  have rs : Ready base stop stored := ⟨imageAfter, ready.live, ready.apart, ready.canonical⟩
  have load := stepCopyLoad ready pc
  have store := stepCopyStore rf rfl
  let source := {s with cpu := incrementSource base s.cpu}
  let dest := {s with cpu := incrementDestination base s.cpu}
  let remaining := {s with cpu := decrementRequest base s.cpu}
  have ra : Ready base stop source := rs.replaceCpu _ rfl ready.live
  have rb : Ready base stop dest := rs.replaceCpu _ rfl ready.live
  have rc : Ready base stop remaining := rs.replaceCpu _ rfl ready.live
  have w53 : Walk base stop [idle base 53 4] stored source := by
    have w := stepAddQ (i := 53) (by decide) .rax (.imm 1) 4 rfl rfl rfl rs rfl (by decide)
    rw [immQ] at w
    exact w
  have w54 : Walk base stop [idle base 54 4] source dest := by
    have w := stepAddQ (i := 54) (by decide) .r8 (.imm 1) 4 rfl rfl rfl ra rfl (by decide)
    rw [immQ] at w
    exact w
  have w55 : Walk base stop [idle base 55 4] dest remaining := by
    have w := stepSubQ (i := 55) (by decide) .r9 (.imm 1) 4 rfl rfl rfl rb rfl (by decide)
    rw [immQ] at w
    exact w
  have c56 : Cc.eval .e remaining.cpu.flags = decide (s.cpu.regs.r9 = 1) := by
    change (Flags.sub .q s.cpu.regs.r9 1 _).zf = _
    rw [equalQ]
    apply Bool.eq_iff_iff.mpr
    simp [beq_iff_eq]
  have w56 := stepChoose (i := 56) (j := 59) (by decide) (by decide) .e 6 2
    rfl rc rfl (by decide) (by decide) _ c56
  have front := load.append (store.append (w53.append (w54.append w55)))
  unfold byteTrace afterByte
  by_cases done : s.cpu.regs.r9 = 1
  · simp only [if_pos done] at w56 ⊢
    exact front.append w56
  simp only [if_neg done] at w56 ⊢
  let pending := {s with cpu := toSite base 57 remaining.cpu}
  let payload := {s with cpu := decrementPayload base s.cpu}
  have rd : Ready base stop pending := rs.replaceCpu _ rfl ready.live
  have re : Ready base stop payload := rs.replaceCpu _ rfl ready.live
  have w57 : Walk base stop [idle base 57 4] pending payload := by
    have w := stepSubQ (i := 57) (by decide) .rdx (.imm 1) 4 rfl rfl rfl rd rfl (by decide)
    rw [immQ] at w
    exact w
  have c58 : Cc.eval .ne payload.cpu.flags = decide (s.cpu.regs.rdx ≠ 1) := by
    change (!(Flags.sub .q s.cpu.regs.rdx 1 _).zf) = _
    rw [equalQ]
    apply Bool.eq_iff_iff.mpr
    simp
  have w58 := stepChoose (i := 58) (j := 51) (by decide) (by decide) .ne (-26) 2
    rfl re rfl (by decide) (by decide) _ c58
  by_cases last : s.cpu.regs.rdx = 1
  · have cont : ¬s.cpu.regs.rdx ≠ 1 := fun h => h last
    simp only [if_neg cont] at w58
    simp only [if_pos last]
    exact front.append (w56.append (w57.append w58))
  · simp only [if_pos last] at w58
    simp only [if_neg last]
    exact front.append (w56.append (w57.append w58))

end Quic.StreamRead.X86_64
