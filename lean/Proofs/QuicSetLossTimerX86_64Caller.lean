import Expected.QuicSetLossTimerX86_64Caller
import Proofs.QuicSetLossTimerRelinked
import Proofs.QuicCloseTimerX86_64Prefix

namespace Quic.SetLossTimer.X86_64
open X86
open Quic.PTOPeriod (Event)
open Quic.PTOPeriod.Linked (Profile callLength)
open Quic.SetLossTimer.Linked (Site callOffset)
open Quic.CloseTimer.X86_64 (call_effect)

private theorem cancelAdd (x y z : Val) (eq : x + y = x + z) : z = y := by
  bv_omega

private theorem directDecode (p : Profile) (site : Site) (pc delta : Val)
    (profile : p = .linuxX86 ∨ p = .macosX86 ∨ p = .windowsX86)
    (incoming : site ∈ Relinked.incoming p)
    (target : (callOffset p site.call).map (pc + ·) = some (pc + delta)) :
    callerDecode site.call = some ⟨.call (.rel (delta - 5)), 5⟩ := by
  rcases profile with rfl | rfl | rfl
  all_goals
    simp only [Relinked.incoming, List.mem_cons, List.not_mem_nil, or_false] at incoming
    rcases incoming with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      change some (pc + _) = some (pc + delta) at target
      have eq := Option.some.inj target
      have raw : delta = _ := cancelAdd pc _ delta eq
      rw [raw]
      decide

theorem caller_equal : CallerExpected := by
  intro p s slide site profile incoming pc target link sp live first move address branch canonical
  let a : Cpu := {s with rip := pc - 7, regs := {s.regs with rdi := s.regs.rbx}}
  let b : Cpu := {a with rip := pc, regs := {a.regs with rsi := s.regs.r15 + 208}}
  let displacement := target - pc - 5
  let i0 : Instr := ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  let i1 : Instr := ⟨.lea .q .rsi {base := some .r15, disp := 208}, 7⟩
  let i2 : Instr := ⟨.call (.rel displacement), 5⟩
  have decode0 : callerDecode (callerLoad s s.rip 3) = some i0 := by rw [first, move]; decide
  have decode1 : callerDecode (callerLoad a a.rip 7) = some i1 := by
    change callerDecode (callerLoad s (pc - 7) 7) = some i1
    rw [address]
    decide
  have placement := Quic.SetLossTimer.Relinked.placements p slide site (List.mem_append_left _ incoming)
  have geometry : pc + 5 = link := by
    rcases profile with rfl | rfl | rfl <;> rfl
  have nested : site.target = none := by
    rcases profile with rfl | rfl | rfl <;>
      simp only [Relinked.incoming, List.mem_cons, List.not_mem_nil, or_false] at incoming
    all_goals rcases incoming with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have lands : (callOffset p site.call).map (pc + ·) = some target := by
    simpa [pc, target, Relinked.destination, nested]
      using placement.1
  have decode2 : callerDecode (callerLoad b b.rip 5) = some i2 := by
    change callerDecode (callerLoad s pc 5) = some i2
    rw [branch]
    exact directDecode p site pc (target - pc) profile incoming
      (by rw [show pc + (target - pc) = target by bv_omega]; exact lands)
  have ha : step i0 s = a := by
    simp [i0, a, first, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.writeView]
    bv_omega
  have hb : step i1 a = b := by
    simp [i1, a, b, step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView, Ea.offset]
    bv_omega
  have dest : b.rip + 5#64 + displacement = target := by
    change pc + 5 + (target - pc - 5) = target
    bv_omega
  have aliveA : a.ms = none := live
  have aliveB : b.ms = none := live
  have hc := call_effect b displacement aliveB (by rw [dest]; exact canonical)
  have fetched : CallerFetched s
      [(3, observe i0 s), (7, observe i1 a), (5, observe i2 b)] (step i2 b) := by
    apply CallerFetched.next live decode0
    rw [ha]
    apply CallerFetched.next aliveA decode1
    rw [hb]
    exact .next aliveB decode2 .done
  have obs0 : observe i0 s = (pc - 10, none, none) := by simp [i0, observe, Quic.PTOPeriod.X86_64.observe, first]
  have obs1 : observe i1 a = (pc - 7, none, none) := rfl
  have obs2 : observe i2 b = (pc, none, some (sp, 8)) := rfl
  refine ⟨step i2 b, by simpa only [obs0, obs1, obs2] using fetched, ?_⟩
  change step ⟨.call (.rel displacement), 5⟩ b = _ at hc
  rw [show step i2 b = _ from hc, dest]
  exact ⟨live, rfl, rfl, congrArg (s.mem.writeSize .q sp) geometry⟩

end Quic.SetLossTimer.X86_64
