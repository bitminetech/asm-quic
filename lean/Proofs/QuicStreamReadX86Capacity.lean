import Proofs.QuicStreamReadX86Steps

namespace Quic.StreamRead.X86_64

open X86 Quic.Baseline Quic.Put24.Contract
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def destinationStart (s : Cpu) : Val := s.mem.readSize .q (s.regs.rcx + 16)
def destinationExtent (s : Cpu) : Val := s.mem.readSize .q (s.regs.rcx + 8)
def requested (s : Cpu) : Val := s.mem.readSize .q (s.regs.rdx + 8)

def capacityPrefix (base : Address) (s : Cpu) : Cpu :=
  let a := put base 1 s .rax (destinationStart s)
  let b := put base 2 a .r10 (destinationExtent s)
  sub base 3 b .r10 (destinationStart s)

def capacityCompare (base : Address) (s : Cpu) : Cpu :=
  let a := put base 5 (toSite base 4 (capacityPrefix base s)) .r9 (requested s)
  setFlags base 6 a (Flags.sub .q (destinationExtent s - destinationStart s) (requested s) a.flags)

def capacityCount (base : Address) (s : Cpu) : Cpu :=
  testWord base 8 (toSite base 7 (capacityCompare base s)) (requested s) (requested s)

def afterCapacity (base : Address) (s : Cpu) : Cpu :=
  if destinationExtent s < destinationStart s then toSite base 67 (capacityPrefix base s)
  else if destinationExtent s - destinationStart s < requested s then toSite base 67 (capacityCompare base s)
  else toSite base (if requested s = 0#64 then 69 else 9) (capacityCount base s)

def capacityTrace (base : Address) (s : Cpu) : List Access :=
  [readAt base 0 4 (s.regs.rcx + 16), readAt base 1 4 (s.regs.rcx + 8), idle base 2 3, idle base 3 6] ++
  if destinationExtent s < destinationStart s then [] else
  [readAt base 4 4 (s.regs.rdx + 8), idle base 5 3, idle base 6 6] ++
  if destinationExtent s - destinationStart s < requested s then [] else [idle base 7 3, idle base 8 6]

theorem capacityWalk {base resume : Address} {s : State} (ready : Ready base resume s)
    (pc : s.cpu.rip = site base 0) :
    Walk base resume (capacityTrace base s.cpu) s {s with cpu := afterCapacity base s.cpu} := by
  let a := {s with cpu := put base 1 s.cpu .rax (destinationStart s.cpu)}
  let b := {s with cpu := put base 2 a.cpu .r10 (destinationExtent s.cpu)}
  let c := {s with cpu := capacityPrefix base s.cpu}
  have ra : Ready base resume a := ready.replaceCpu _ rfl ready.live
  have rb : Ready base resume b := ready.replaceCpu _ rfl ready.live
  have rc : Ready base resume c := ready.replaceCpu _ rfl ready.live
  have w0 : Walk base resume [readAt base 0 4 (s.cpu.regs.rcx + 16)] s a := by
    have w := stepMov (i := 0) (by decide) .rax (.mem {base := some .rcx, disp := 16}) 4
      rfl rfl rfl ready pc (by decide)
    simpa [observe, Ea.addr, Ea.offset, Regs.get, regMemQ, readAt, pc, a, destinationStart] using w
  have w1 : Walk base resume [readAt base 1 4 (s.cpu.regs.rcx + 8)] a b := by
    have w := stepMov (i := 1) (by decide) .r10 (.mem {base := some .rcx, disp := 8}) 4
      rfl rfl rfl ra rfl (by decide)
    simpa [observe, Ea.addr, Ea.offset, Regs.get, regMemQ, readAt, b, a, put, toSite,
      Regs.set, destinationExtent] using w
  have w2 : Walk base resume [idle base 2 3] b c := by
    have w := stepSubQ (i := 2) (by decide) .r10 (.reg .rax) 3
      rfl rfl rfl rb rfl (by decide)
    simpa [observe, idle, b, a, c, capacityPrefix, put, toSite, Regs.get, Regs.set, regQ] using w
  have branch1 : Cc.eval .b c.cpu.flags = decide (destinationExtent s.cpu < destinationStart s.cpu) :=
    belowQ _ _ _
  have w3 := stepChoose (i := 3) (j := 67) (by decide) (by decide) .b 211 6
    rfl rc rfl (by decide) (by decide) _ branch1
  have prefixWalk := w0.append (w1.append w2)
  unfold capacityTrace afterCapacity
  by_cases badStart : destinationExtent s.cpu < destinationStart s.cpu
  · simp only [if_pos badStart] at w3 ⊢
    exact prefixWalk.append w3
  simp only [if_neg badStart] at w3 ⊢
  let d := {s with cpu := toSite base 4 c.cpu}
  let e := {s with cpu := put base 5 d.cpu .r9 (requested s.cpu)}
  let f := {s with cpu := capacityCompare base s.cpu}
  have rd : Ready base resume d := ready.replaceCpu _ rfl ready.live
  have re : Ready base resume e := ready.replaceCpu _ rfl ready.live
  have rf : Ready base resume f := ready.replaceCpu _ rfl ready.live
  have w4 : Walk base resume [readAt base 4 4 (s.cpu.regs.rdx + 8)] d e := by
    have w := stepMov (i := 4) (by decide) .r9 (.mem {base := some .rdx, disp := 8}) 4
      rfl rfl rfl rd rfl (by decide)
    simpa [observe, Ea.addr, Ea.offset, Regs.get, regMemQ, readAt, e, d, c, capacityPrefix,
      sub, put, toSite, Regs.set, requested] using w
  have w5 : Walk base resume [idle base 5 3] e f := by
    exact stepCmpQ (i := 5) (by decide) .r10 .r9 3 rfl re rfl (by decide)
  have branch2 : Cc.eval .b f.cpu.flags =
      decide (destinationExtent s.cpu - destinationStart s.cpu < requested s.cpu) := belowQ _ _ _
  have w6 := stepChoose (i := 6) (j := 67) (by decide) (by decide) .b 198 6
    rfl rf rfl (by decide) (by decide) _ branch2
  have mid := prefixWalk.append (w3.append (w4.append w5))
  by_cases badCount : destinationExtent s.cpu - destinationStart s.cpu < requested s.cpu
  · simp only [if_pos badCount] at w6 ⊢
    exact mid.append w6
  simp only [if_neg badCount] at w6 ⊢
  let g := {s with cpu := toSite base 7 f.cpu}
  let h := {s with cpu := capacityCount base s.cpu}
  have rg : Ready base resume g := ready.replaceCpu _ rfl ready.live
  have rh : Ready base resume h := ready.replaceCpu _ rfl ready.live
  have w7 : Walk base resume [idle base 7 3] g h := by
    have w := stepTestQ (i := 7) (by decide) .r9 (.reg .r9) 3
      rfl rfl rfl rg rfl (by decide)
    simpa [observe, idle, regQ, g, h, f, capacityCount, capacityCompare, capacityPrefix,
      Regs.get, Regs.set, put, toSite, setFlags, sub] using w
  have branch3 : Cc.eval .e h.cpu.flags = decide (requested s.cpu = 0#64) := by
    change (Flags.logic .q (requested s.cpu &&& requested s.cpu) _ _).zf = _
    rw [BitVec.and_self, logicalZero]
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, decide_eq_true_eq])
  have w8 := stepChoose (i := 8) (j := 69) (by decide) (by decide) .e 195 6
    rfl rh rfl (by decide) (by decide) _ branch3
  exact mid.append (w6.append (w7.append w8))

end Quic.StreamRead.X86_64
