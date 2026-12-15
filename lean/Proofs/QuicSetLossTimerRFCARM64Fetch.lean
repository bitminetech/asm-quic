import Expected.QuicSetLossTimerRFCARM64Fetch

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.PTOPeriod.ARM64 (addr)
open Quic.SetLossTimer.ARM64 (Event observe)

theorem fetch : FetchExpected := by
  intro base s index instruction loaded pc decoded
  obtain ⟨aligned, executable, word⟩ := loaded index
  rw [pc]
  simp only [program, Program.fetchMem, aligned, executable, word, decoded, Bool.not_true,
    if_false, ne_eq, not_true_eq_false]
  rfl

theorem passivePC (s : State) (pc : Word) : passive (s.setPC pc) = passive s := by rfl
theorem passiveMem (s : State) (m : Memory) : passive (s.setMem m) = passive s := by rfl
theorem passivePS (s : State) (flags : PState) : passive (s.setPState flags) = passive s := by rfl
theorem passiveAdv (s : State) : passive (s.advancePC) = passive s := by rfl
theorem passiveR0 (s : State) (v : Word) : passive (s.writeReg64 (.gpr 0) v) = passive s := by rfl
theorem passiveR1 (s : State) (v : Word) : passive (s.writeReg64 (.gpr 1) v) = passive s := by rfl
theorem passiveR2 (s : State) (v : Word) : passive (s.writeReg64 (.gpr 2) v) = passive s := by rfl
theorem passiveR3 (s : State) (v : Word) : passive (s.writeReg64 (.gpr 3) v) = passive s := by rfl
theorem passiveR4 (s : State) (v : Word) : passive (s.writeReg64 (.gpr 4) v) = passive s := by rfl
theorem passiveR5 (s : State) (v : Word) : passive (s.writeReg64 (.gpr 5) v) = passive s := by rfl
theorem passiveR6 (s : State) (v : Word) : passive (s.writeReg64 (.gpr 6) v) = passive s := by rfl
theorem passiveR7 (s : State) (v : Word) : passive (s.writeReg64 (.gpr 7) v) = passive s := by rfl
theorem passiveR8 (s : State) (v : Word) : passive (s.writeReg64 (.gpr 8) v) = passive s := by rfl
theorem passiveR9 (s : State) (v : Word) : passive (s.writeReg64 (.gpr 9) v) = passive s := by rfl
theorem passiveR10 (s : State) (v : Word) : passive (s.writeReg64 (.gpr 10) v) = passive s := by rfl
theorem passiveR11 (s : State) (v : Word) : passive (s.writeReg64 (.gpr 11) v) = passive s := by rfl
theorem passiveR12 (s : State) (v : Word) : passive (s.writeReg64 (.gpr 12) v) = passive s := by rfl
theorem passiveR13 (s : State) (v : Word) : passive (s.writeReg64 (.gpr 13) v) = passive s := by rfl
theorem passiveR14 (s : State) (v : Word) : passive (s.writeReg64 (.gpr 14) v) = passive s := by rfl
theorem passiveR15 (s : State) (v : Word) : passive (s.writeReg64 (.gpr 15) v) = passive s := by rfl
theorem passiveR16 (s : State) (v : Word) : passive (s.writeReg64 (.gpr 16) v) = passive s := by rfl
theorem passiveR17 (s : State) (v : Word) : passive (s.writeReg64 (.gpr 17) v) = passive s := by rfl
theorem passiveR19 (s : State) (v : Word) : passive (s.writeReg64 (.gpr 19) v) = passive s := by rfl
theorem passiveR20 (s : State) (v : Word) : passive (s.writeReg64 (.gpr 20) v) = passive s := by rfl
theorem passiveR21 (s : State) (v : Word) : passive (s.writeReg64 (.gpr 21) v) = passive s := by rfl
theorem passiveR22 (s : State) (v : Word) : passive (s.writeReg64 (.gpr 22) v) = passive s := by rfl
theorem passiveR29 (s : State) (v : Word) : passive (s.writeReg64 (.gpr 29) v) = passive s := by rfl
theorem passiveR30 (s : State) (v : Word) : passive (s.writeReg64 (.gpr 30) v) = passive s := by rfl
theorem passiveSP (s : State) (v : Word) : passive (s.writeReg64 .sp v) = passive s := by rfl

theorem fetchedAt {base : Word} {s t final : State} {i : Instr} {events : List Event}
    {event : Event} (index : Fin words.length)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base index) (decoded : decode words[index.val] = some i)
    (observation : observe s i = event) (execution : (program base).evalInst i s = t)
    (tail : Retired (program base) t events final)
    (stable : passive t = passive s := by
      first
      | simp +zetaDelta only [Reg.x0, Reg.x1, Reg.x2, Reg.lr, passivePC,
          passiveMem,
          passivePS,
          passiveAdv,
          passiveR0,
          passiveR1,
          passiveR2,
          passiveR3,
          passiveR4,
          passiveR5,
          passiveR6,
          passiveR7,
          passiveR8,
          passiveR9,
          passiveR10,
          passiveR11,
          passiveR12,
          passiveR13,
          passiveR14,
          passiveR15,
          passiveR16,
          passiveR17,
          passiveR19,
          passiveR20,
          passiveR21,
          passiveR22,
          passiveR29,
          passiveR30,
          passiveSP] <;> done
      | rfl) :
    Retired (program base) s (event :: events) final := by
  rw [← observation]
  exact .next running (fetch base s index i loaded pc decoded) (by rw [execution]; exact stable) (execution ▸ tail)

end Quic.SetLossTimer.RFC9002.ARM64
