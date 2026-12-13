import Proofs.QuicDerSigGetX86_64Execution
import Proofs.QuicDerSigGetLinked
import Expected.QuicDerSigGetX86_64Baseline

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Quic.DerSigGet.X86_64
open X86
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address address_add callReturn region)
open Quic.Put24.Contract (Load)

def jumpCall (s : Cpu) (ret dest : Address) : Cpu :=
  { s with regs := s.regs.set .rsp (s.regs.rsp - 8), rip := dest,
           mem := s.mem.writeSize .q (s.regs.rsp - 8) ret }

private theorem actualCall (s : Cpu) (displacement : Int) (dest : Address) (live : s.ms = none)
    (pc : s.rip + 5#64 + (displacement : Address) = dest) (canonicalTarget : canonical dest = true) :
    step ⟨.call (.rel displacement), 5⟩ s = jumpCall s (address s.rip 5) dest := by
  simp [step, Cpu.stopped, live, address, pc, canonicalTarget, Cpu.push, Cpu.setReg, Cpu.setRip,
    jumpCall, Value.writeView, Value.trunc, Regs.set, Regs.get, Size.mask, Cpu.writeMem]

theorem callStep {os : OS} {l inner : Load os.profile} {g : Invocation} {s : Cpu} {site : Nat}
    (h : Loaded os l g) (link : Nested l inner site) (which : site = 121 ∨ site = 163)
    (img : HasImage l.actualEntry s.mem) (pc : s.rip = address l.actualEntry site)
    (live : s.ms = none) (sp : s.regs.rsp = g.cpu.regs.rsp - 72) :
    let slot := s.regs.rsp - 8
    let t := jumpCall s (callReturn inner) inner.actualEntry
    Executes l.actualEntry (integerActual l) [⟨s.rip, none, some (slot, 8)⟩] s t ∧
      (∀ i < 8, g.writable (address slot i) ∧ canonical (address slot i) = true) := by
  let p := key (os := os) l g.cpu
  have siteWidth : os.profile.callLength = 5 := by cases os <;> rfl
  have dest : inner.actualEntry = integerActual l := link.2.2.2.1
  have target : canonical inner.actualEntry = true := by
    rw [dest]
    have valid : (region p.integerEntry Quic.DerIntGet.X86_64.image.length).Valid :=
      h.geometry.valid _ (by simp [p])
    have code := Quic.DerIntGet.contains_of_index p.integerEntry valid
      (show 0 < Quic.DerIntGet.X86_64.image.length by decide)
    rw [Quic.DerIntGet.address_zero] at code
    exact (h.executable _ (Or.inr code)).2
  have actual : inner.actualEntry = l.actualEntry - 224 := by
    rw [dest, actualIntegerDistance h.linked]
    cases os <;> rfl
  have ret : callReturn inner = address s.rip 5 := by
    rw [callReturn, siteWidth, link.2.2.2.2, pc]
  constructor
  · rcases which with rfl | rfl
    · have decoded := fetchImage (integer := integerActual l) img ⟨25, by decide⟩ pc
      have semantics : step (inst ⟨25, by decide⟩) s =
          jumpCall s (callReturn inner) inner.actualEntry := by
        change step ⟨.call (.rel (-350)), 5⟩ s = _
        rw [ret]
        apply actualCall s (-350) _ live _ target
        rw [pc, actual]
        change l.actualEntry + 121#64 + 5#64 + (-350 : Address) = l.actualEntry - 224
        bv_omega
      have done : Executes l.actualEntry (integerActual l) [] (step (inst ⟨25, by decide⟩) s)
          (jumpCall s (callReturn inner) inner.actualEntry) := by rw [semantics]; exact .stop _
      exact .next live decoded done
    · have decoded := fetchImage (integer := integerActual l) img ⟨35, by decide⟩ pc
      have semantics : step (inst ⟨35, by decide⟩) s =
          jumpCall s (callReturn inner) inner.actualEntry := by
        change step ⟨.call (.rel (-392)), 5⟩ s = _
        rw [ret]
        apply actualCall s (-392) _ live _ target
        rw [pc, actual]
        change l.actualEntry + 163#64 + 5#64 + (-392 : Address) = l.actualEntry - 224
        bv_omega
      have done : Executes l.actualEntry (integerActual l) [] (step (inst ⟨35, by decide⟩) s)
          (jumpCall s (callReturn inner) inner.actualEntry) := by rw [semantics]; exact .stop _
      exact .next live decoded done
  · intro i hi
    have range : p.stackWritable.Valid := by
      have size : os.profile.stack = 8 := by cases os <;> rfl
      have valid : (p.stack os.profile).Valid := h.geometry.valid _ (by simp [p])
      change (region (p.sp - 80) 80).Valid
      apply Quic.DerIntGet.valid_mono (m := 80 + os.profile.stack) (by omega)
      exact valid
    have slot : s.regs.rsp - 8 = p.sp - 80 := by
      rw [sp]
      change g.cpu.regs.rsp - 72#64 - 8#64 = g.cpu.regs.rsp - 80#64
      bv_omega
    exact h.writable _ (Or.inr (Or.inr (slot.symm ▸ Quic.DerIntGet.contains_of_index _
      range (Nat.lt_trans hi (by decide : 8 < 80)))))

end Quic.DerSigGet.X86_64
