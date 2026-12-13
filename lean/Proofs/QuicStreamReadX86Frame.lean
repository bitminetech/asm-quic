import Proofs.QuicStreamReadX86Copy

namespace Quic.StreamRead.X86_64

open X86 Quic.Baseline Quic.Put24.Contract

def calleeRegs (r : Regs) : Regs :=
  {r with rax := 0, rcx := 0, rdx := 0, rdi := 0, rsi := 0, r8 := 0, r9 := 0, r10 := 0, r11 := 0, rsp := 0}

def calleeCPU (s : Cpu) : Cpu :=
  {s with regs := calleeRegs s.regs, rip := 0, flags := default, mem := default, oracle := default}

theorem frameOfCallee {s t : State} (regs : calleeCPU t.cpu = calleeCPU s.cpu)
    (df : t.cpu.flags.df = s.cpu.flags.df) (state : {t with cpu := s.cpu} = s) : frame s t := by
  refine ⟨?_, df, state⟩
  let restore (v : Cpu) : Cpu :=
    {v with
      regs := {v.regs with
        rax := s.cpu.regs.rax
        rcx := s.cpu.regs.rcx
        rdx := s.cpu.regs.rdx
        rdi := s.cpu.regs.rdi
        rsi := s.cpu.regs.rsi
        r8 := s.cpu.regs.r8
        r9 := s.cpu.regs.r9
        r10 := s.cpu.regs.r10
        r11 := s.cpu.regs.r11
        rsp := s.cpu.regs.rsp}
      rip := s.cpu.rip
      flags := s.cpu.flags
      mem := s.cpu.mem
      oracle := s.cpu.oracle}
  have restored := congrArg restore regs
  exact restored

theorem frameCallee {s t : State} (h : frame s t) : calleeCPU t.cpu = calleeCPU s.cpu := by
  have result := congrArg calleeCPU h.1
  exact result

theorem frameTrans {s t u : State} (a : frame s t) (b : frame t u) : frame s u := by
  apply frameOfCallee ((frameCallee b).trans (frameCallee a)) (b.2.1.trans a.2.1)
  have h := congrArg (fun v : State => {v with cpu := s.cpu}) b.2.2
  exact h.trans a.2.2

theorem afterByteFrame (base : Address) (s : State) :
    frame s {s with cpu := afterByte base s.cpu} := by
  apply frameOfCallee
  · unfold afterByte
    split <;> rfl
  · unfold afterByte
    split <;> rfl
  · rfl

theorem afterByteStable (base : Address) (s : Cpu) :
    let r := (afterByte base s).regs
    r.rcx = s.regs.rcx ∧ r.rdi = s.regs.rdi ∧ r.rsi = s.regs.rsi ∧
      r.r11 = s.regs.r11 ∧ r.rsp = s.regs.rsp := by
  unfold afterByte
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Quic.StreamRead.X86_64
