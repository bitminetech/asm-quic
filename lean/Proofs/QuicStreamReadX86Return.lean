import Proofs.QuicStreamReadX86Steps

namespace Quic.StreamRead.X86_64

open X86 Quic.Baseline Quic.Put24.Contract

def popped (stop : Address) (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .rsp (s.regs.rsp + 8#64), rip := stop}

theorem returnStatusWalk {base stop : Address} {s : State} {i : Nat} {v : Val}
    (hi : i < offsets.length) (hret : i+1 < offsets.length)
    (ins : (encodings[i]'(by exact hi)).2 = ⟨.mov .d (.reg .rax) (.imm v), 5⟩)
    (ret : (encodings[i+1]'(by exact hret)).2 = ⟨.ret, 1⟩)
    (next : offsets[i]! + 5 = offsets[i+1]!)
    (ready : Ready base stop s) (pc : s.cpu.rip = site base i)
    (slot : s.cpu.mem.readSize .q s.cpu.regs.rsp = stop) (safe : canonical stop = true) :
    Walk base stop [idle base i 5, readAt base (i+1) 1 s.cpu.regs.rsp] s
      {s with cpu := popped stop (put base (i+1) s.cpu .rax (Value.trunc .d v))} := by
  let written := {s with cpu := put base (i+1) s.cpu .rax (Value.trunc .d v)}
  have rwritten : Ready base stop written := ready.replaceCpu _ rfl ready.live
  exact (stepWordStatus hi 5 v ins ready pc next).append
    (stepReturn hret ret rwritten rfl slot safe)

theorem invalidReturn {base stop : Address} {s : State}
    (ready : Ready base stop s) (pc : s.cpu.rip = site base 65)
    (slot : s.cpu.mem.readSize .q s.cpu.regs.rsp = stop) (safe : canonical stop = true) :
    Walk base stop [idle base 65 5, readAt base 66 1 s.cpu.regs.rsp] s
      {s with cpu := popped stop (put base 66 s.cpu .rax 2)} :=
  returnStatusWalk (i := 65) (by decide) (by decide) rfl rfl (by decide) ready pc slot safe

theorem capacityReturn {base stop : Address} {s : State}
    (ready : Ready base stop s) (pc : s.cpu.rip = site base 67)
    (slot : s.cpu.mem.readSize .q s.cpu.regs.rsp = stop) (safe : canonical stop = true) :
    Walk base stop [idle base 67 5, readAt base 68 1 s.cpu.regs.rsp] s
      {s with cpu := popped stop (put base 68 s.cpu .rax 1)} :=
  returnStatusWalk (i := 67) (by decide) (by decide) rfl rfl (by decide) ready pc slot safe

theorem okReturn {base stop : Address} {s : State}
    (ready : Ready base stop s) (pc : s.cpu.rip = site base 69)
    (slot : s.cpu.mem.readSize .q s.cpu.regs.rsp = stop) (safe : canonical stop = true) :
    Walk base stop [idle base 69 2, readAt base 70 1 s.cpu.regs.rsp] s
      {s with cpu := popped stop (xorZero base 70 s.cpu .rax)} := by
  let written := {s with cpu := xorZero base 70 s.cpu .rax}
  have rwritten : Ready base stop written := ready.replaceCpu _ rfl ready.live
  exact (stepXorZero (i := 69) (by decide) .rax 2 rfl ready pc (by decide)).append
    (stepReturn (i := 70) (by decide) rfl rwritten rfl slot safe)

end Quic.StreamRead.X86_64
