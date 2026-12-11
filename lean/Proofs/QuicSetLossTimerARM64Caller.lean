import Expected.QuicSetLossTimerARM64Caller
import Proofs.QuicSetLossTimerARM64LossStep
import Proofs.QuicSetLossTimerRelinked

namespace Quic.SetLossTimer.ARM64
open Arm64
open Quic.PTOPeriod.ARM64 (ptr)
open Quic.PTOPeriod.Linked (Profile)
open Quic.SetLossTimer.Linked (Site callOffset)

private theorem cancelAdd (x y z : Word) (eq : x + y = x + z) : z = y := by
  bv_omega

private theorem directDecode (p : Profile) (site : Site) (pc delta : Word)
    (profile : p = .linuxArm ∨ p = .macosArm ∨ p = .windowsArm)
    (incoming : site ∈ Relinked.incoming p)
    (target : (callOffset p site.call).map (pc + ·) = some (pc + delta)) :
    decode (callerWord site.call) = some (.bl delta) := by
  rcases profile with rfl | rfl | rfl
  all_goals
    simp only [Relinked.incoming, List.mem_cons, List.not_mem_nil, or_false] at incoming
    rcases incoming with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      change some (pc + _) = some (pc + delta) at target
      rw [cancelAdd pc _ delta (Option.some.inj target)]
      decide +kernel

private theorem callerFetch (base : Word) (s : State) (word : BitVec 32) (i : Instr)
    (loaded : CallerCode s.mem s.pc word) (decoded : decode word = some i) :
    (program base).fetchMem s.mem s.pc = some i := by
  obtain ⟨aligned, exec, read⟩ := loaded
  simp [program, Program.fetchMem, Program.ofWords, Program.externAt?, Program.hookAtOff?, aligned, exec, read, decoded]

theorem caller_equal : CallerExpected := by
  intro p s slide site profile incoming pc target link running initial move address branch
  let a := (s.writeReg64 .x0 (ptr s 19)).setPC (pc - 4)
  let b := (a.writeReg64 .x1 (ptr s 27 + 208)).setPC pc
  let t := (b.writeReg64 .lr link).setPC target
  let i0 : Instr := .logicalShift .W64 .ORR .x0 .xzr (.gpr 19) .LSL 0
  let i1 : Instr := .addSubImm .W64 .ADD .x1 (.gpr 27) 208 false
  let i2 : Instr := .bl (target - pc)
  have placement := Quic.SetLossTimer.Relinked.placements p slide site (List.mem_append_left _ incoming)
  have nested : site.target = none := by
    rcases profile with rfl | rfl | rfl <;>
      simp only [Relinked.incoming, List.mem_cons, List.not_mem_nil, or_false] at incoming
    all_goals rcases incoming with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have lands : (callOffset p site.call).map (pc + ·) = some target := by
    simpa [pc, target, Relinked.destination, nested] using placement.1
  have fallback : pc + 4#64 = link := by rcases profile with rfl | rfl | rfl <;> rfl
  have decode0 : decode 0xaa1303e0 = some i0 := by decide +kernel
  have decode1 : decode 0x91034361 = some i1 := by decide +kernel
  have decode2 : decode (callerWord site.call) = some i2 := by
    apply directDecode p site pc (target - pc) profile incoming
    rwa [show pc + (target - pc) = target by bv_omega]
  have ha : (program target).evalInst i0 s = a := by
    change (s.writeReg64 .x0 (0 ||| shift64 (ptr s 19) .LSL 0)).advancePC = _
    simp [shift64, a, State.advancePC, State.setPC, State.writeReg64, initial]
    bv_omega
  have hb : (program target).evalInst i1 a = b := by
    change (a.writeReg64 .x1 (AddWithCarry64 (ptr a 27) 208 false).1).advancePC = _
    rw [noCarryAdd]
    simp [a, b, State.advancePC, State.setPC, State.writeReg64, ptr,
      State.readReg64, RegFile.read, RegFile.write]
    bv_omega
  have ht : (program target).evalInst i2 b = t := by
    change (b.writeReg64 .lr (pc + 4#64)).setPC (pc + (target - pc)) = _
    rw [fallback, show pc + (target - pc) = target by bv_omega]
  have aRunning : a.status = .Running := running
  have bRunning : b.status = .Running := running
  have f0 := callerFetch target s _ i0 (initial ▸ move) decode0
  have f1 := callerFetch target a _ i1 address decode1
  have f2 := callerFetch target b _ i2 branch decode2
  have fetched : Fetched (program target) s [observe s i0, observe a i1, observe b i2] t := by
    refine .next running f0 ?_
    rw [ha]
    refine .next aRunning f1 ?_
    rw [hb]
    refine .next bRunning f2 ?_
    rw [ht]
    exact .done _
  refine ⟨t, ?_, running, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simpa [observe, Quic.PTOPeriod.ARM64.observe, initial, i0, i1, i2, a, b, State.setPC] using fetched
  · simp [t, b, a, ptr, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  · simp [t, b, a, ptr, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  · simp [t, ptr, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]

end Quic.SetLossTimer.ARM64
