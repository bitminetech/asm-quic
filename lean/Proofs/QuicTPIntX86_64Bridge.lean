import Expected.QuicTPIntX86_64Bridge
import Expected.QuicTPIntX86_64BridgeTrace

namespace Quic.TPInt.X86_64

open X86

set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

private theorem fetchAt (base : Val) (s : Cpu) (off : Nat) (i : Instr)
    (pc : s.rip = address base off) (image : memoryImage base s.mem = bytes)
    (small : off < 2^64) (found : decode (bytes.drop off) = some (.instruction i)) :
    fetch base s = some (.instruction i) := by
  unfold fetch
  have diff : address base off - base = BitVec.ofNat 64 off := by unfold address; bv_omega
  rw [pc,image,diff,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  exact found

theorem fetched_next (base : Val) (s t u : Cpu) (i : Instr) (off : Nat) (tail : List Val)
    (live : s.ms = none) (pc : s.rip = address base off) (image : memoryImage base s.mem = bytes)
    (small : off < 2^64) (found : decode (bytes.drop off) = some (.instruction i))
    (effect : step i s = t) (run : Fetched base t tail u) :
    Fetched base s (address base off :: tail) u := by
  have chain := Fetched.next live (fetchAt base s off i pc image small found) (effect.symm ▸ run)
  rwa [pc] at chain

theorem observed_next (base : Val) (s t u : Cpu) (i : Instr) (off : Nat)
    {tail : List Val} {events : List Observation}
    (live : s.ms = none) (pc : s.rip = address base off) (image : memoryImage base s.mem = bytes)
    (small : off < 2^64) (found : decode (bytes.drop off) = some (.instruction i))
    (effect : step i s = t) (run : Fetched base t tail u ∧ AddressFetched base t events u) :
    Fetched base s (address base off :: tail) u ∧ AddressFetched base s (observeWrapper s i ++ events) u :=
  ⟨fetched_next base s t u i off tail live pc image small found effect run.1,
    .next live (fetchAt base s off i pc image small found) (effect.symm ▸ run.2)⟩

theorem moveRegQ (s : Cpu) (g h : GPR) (live : s.ms = none) :
    step ⟨.mov .q (.reg g) (.reg h), 3⟩ s =
      (s.setReg .q g (s.regs.get h)).setRip (s.rip+3#64) := by
  have mask (x : Val) : x &&& Size.mask .q = x := BitVec.and_allOnes
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Value.trunc, mask]

private theorem advance (base : Val) (i j : Nat) :
    address base i + BitVec.ofNat 64 j = address base (i+j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem first (base : Val) (s : Cpu) (pc : s.rip = address base 39)
    (live : s.ms = none) (image : memoryImage base s.mem = bytes) :
    Fetched base s (bridgePCs base 0)
      {s with rip := address base (writerSetupOffset 0), regs := bridgeRegs 0 s} ∧
    AddressFetched base s (bridgeEvents base 0 s.regs.rsp)
      {s with rip := address base (writerSetupOffset 0), regs := bridgeRegs 0 s} := by
  let a := {s with regs := {s.regs with rsi := s.regs.r13}, rip := address base 42}
  let t := {s with rip := address base (writerSetupOffset 0), regs := bridgeRegs 0 s}
  have ex0 : step ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩ s = a := by
    rw [moveRegQ s .rsi .r13 live]
    have pc' : s.rip+3#64 = address base 42 := pc ▸ advance base 39 3
    rw [pc']
    rfl
  have ex1 : step ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ a = t := by
    have on : a.ms = none := live
    have pc' : a.rip+5#64 = address base 47 := advance base 42 5
    simp [step, Cpu.stopped, live, on, Ea.offset, Regs.get, Regs.set, Cpu.setReg, Cpu.setRip, Value.writeView,
      pc', a, t, bridgeRegs, writerSetupOffset]
  have walk := observed_next base s a t _ 39 live pc image (by decide) (by decide +kernel) ex0
    (observed_next base a t t _ 42 live rfl image (by decide) (by decide +kernel) ex1 ⟨.done t,.done t⟩)
  exact ⟨walk.1,by simpa [bridgeEvents,observeWrapper,pc,a] using walk.2⟩

private theorem afterCopy (base : Val) (stage : Fin 3) (s : Cpu)
    (other : stage = 1 ∨ stage = 2)
    (pc : s.rip = address base (beforeWriter stage))
    (live : s.ms = none) (image : memoryImage base s.mem = bytes) :
    Fetched base s (bridgePCs base stage)
      {s with rip := address base (writerSetupOffset stage), regs := bridgeRegs stage s} ∧
    AddressFetched base s (bridgeEvents base stage s.regs.rsp)
      {s with rip := address base (writerSetupOffset stage), regs := bridgeRegs stage s} := by
  let off := beforeWriter stage
  let a := {s with regs := {s.regs with rax := s.regs.rdi}, rip := address base (off+3)}
  let b := {a with rip := address base (off+6)}
  let t := {s with rip := address base (writerSetupOffset stage), regs := bridgeRegs stage s}
  have ex0 : step ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ s = a := by
    rw [moveRegQ s .rax .rdi live]
    have pc' : s.rip+3#64 = address base (off+3) := pc ▸ advance base off 3
    rw [pc']
    rfl
  have ex1 : step ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩ a = b := by
    rw [moveRegQ a .rdi .rax live]
    have pc' : a.rip+3#64 = address base (off+6) := advance base (off+3) 3
    rw [pc']
    rfl
  let tailEvents : List Observation :=
    .fetch (address base (off+6)) :: (if stage = 1 then [.read (s.regs.rsp+56) 8] else [])
  have tail : Fetched base b [address base (off+6)] t ∧ AddressFetched base b tailEvents t := by
    rcases other with rfl | rfl
    · have ex2 : step ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 56}), 5⟩ b = t := by
        have on : b.ms = none := live
        have pc' : b.rip+5#64 = address base 123 := advance base 118 5
        simp [step, Cpu.stopped, live, on, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
          Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset, Regs.get, Regs.set,
          Cpu.setReg, Cpu.setRip, Value.writeView, pc', b, a, t, bridgeRegs, writerSetupOffset]
      have walk := observed_next base b t t _ 118 live rfl image (by decide) (by decide +kernel) ex2 ⟨.done t,.done t⟩
      exact ⟨walk.1,by simpa [tailEvents,observeWrapper,Ea.addr,Ea.offset,Regs.get,b,a,off,beforeWriter] using walk.2⟩
    · have ex2 : step ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩ b = t := by
        rw [moveRegQ b .rsi .r12 live]
        have pc' : b.rip+3#64 = address base 197 := advance base 194 3
        rw [pc']
        rfl
      have walk := observed_next base b t t _ 194 live rfl image (by decide) (by decide +kernel) ex2 ⟨.done t,.done t⟩
      exact ⟨walk.1,by simpa [tailEvents,observeWrapper,Ea.addr,Ea.offset,Regs.get,b,a,off,beforeWriter] using walk.2⟩
  rcases other with rfl | rfl
  · have walk := observed_next base s a t _ 112 live pc image (by decide) (by decide +kernel) ex0
      (observed_next base a b t _ 115 live rfl image (by decide) (by decide +kernel) ex1 tail)
    exact ⟨walk.1,by simpa [bridgeEvents,observeWrapper,tailEvents,pc,off,a,beforeWriter] using walk.2⟩
  · have walk := observed_next base s a t _ 188 live pc image (by decide) (by decide +kernel) ex0
      (observed_next base a b t _ 191 live rfl image (by decide) (by decide +kernel) ex1 tail)
    exact ⟨walk.1,by simpa [bridgeEvents,observeWrapper,tailEvents,pc,off,a,beforeWriter] using walk.2⟩

private theorem bridge_runs (base : Val) (stage : Fin 3) (s : Cpu)
    (pc : s.rip = address base (beforeWriter stage)) (live : s.ms = none)
    (image : memoryImage base s.mem = bytes) :
    Fetched base s (bridgePCs base stage)
      {s with rip := address base (writerSetupOffset stage), regs := bridgeRegs stage s} ∧
    AddressFetched base s (bridgeEvents base stage s.regs.rsp)
      {s with rip := address base (writerSetupOffset stage), regs := bridgeRegs stage s} := by
  have types : stage = 0 ∨ stage = 1 ∨ stage = 2 := by
    have := stage.isLt
    rcases stage with ⟨n,h⟩
    simp only [Fin.ext_iff] at *
    omega
  rcases types with rfl | other
  · exact first base s pc live image
  · exact afterCopy base stage s other pc live image

theorem bridge_equal : BridgeExpected :=
  fun base stage s pc live image => (bridge_runs base stage s pc live image).1

theorem bridge_trace_equal : BridgeTraceExpected :=
  fun base stage s pc live image => (bridge_runs base stage s pc live image).2

end Quic.TPInt.X86_64
