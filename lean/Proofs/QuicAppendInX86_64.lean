import Expected.QuicAppendInX86_64
import Proofs.QuicAppendInBaseline
import Proofs.QuicTlsAppendX86_64Aligned

namespace Quic.AppendIn.X86_64

open X86 Quic.TlsAppend
open Quic.TlsAppend.X86_64 (OS)

private theorem tailView (os : OS) (i : Invocation os.profile) (s : TlsAppend.X86_64.State) :
    View (target os) i s (atLeaf (os := os) i s) := by
  have frame (t) (h : TlsAppend.X86_64.frame (atLeaf (os := os) i s) t) : TlsAppend.X86_64.frame s t := by
    obtain ⟨core, dir, ambient⟩ := h
    refine ⟨?_, dir, ?_⟩
    · exact congrArg (fun cpu : Cpu => {cpu with rip := s.cpu.rip}) core
    · exact congrArg (fun state : TlsAppend.X86_64.State => {state with cpu := s.cpu}) ambient
  refine ⟨rfl, rfl, rfl, frame, ?_⟩
  intro t h
  exact ⟨h.1, h.2.1, h.2.2.1, frame t h.2.2.2⟩

private theorem checked (os : OS) : CheckedTail (target os) := by
  intro i s entry
  let q := atLeaf (os := os) i s
  have h : Ready os i s := entry.ready
  have live : s.cpu.ms = none := by
    obtain ⟨_, _, _, body⟩ := h.leaf.body
    exact body.live
  have canonicalTarget : canonical i.leaf.actualEntry = true := by
    simpa [atOffset] using (h.leaf.image 0 (by decide)).2.2
  let inst : Instr := ⟨.jmp (.rel (-18453)), 5⟩
  have parse : decode (snapshot s.cpu.mem.read s.cpu.rip 5) = some inst := by
    rw [h.pc, h.bytes]
    cases os <;> rfl
  have dest : s.cpu.rip + 5#64 + (-18453#64) = i.leaf.actualEntry := by
    rw [h.pc, ← destination_of_tail i]
    cases os <;> simp only [OS.profile, tailDisplacement] <;> bv_omega
  have destNormalized : s.cpu.rip + 5#64 + 18446744073709533163#64 = i.leaf.actualEntry := dest
  have stepped : {s with cpu := X86.step inst s.cpu} = q := by
    simp [inst, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, destNormalized, canonicalTarget, q, atLeaf]
  have ev : TlsAppend.X86_64.observe inst s.cpu = headEvent i := by
    change TlsAppend.Access.mk s.cpu.rip 5 none none = _
    rw [h.pc]
    cases os <;> rfl
  refine ⟨q, ?_, h.leaf, tailView os i s, ?_⟩
  · refine ⟨inst, (fun same => first_return entry (h.pc.symm.trans same)), live, parse, ?_, ev.symm, stepped.symm⟩
    intro j hj
    rw [h.pc]
    exact h.execute j hj
  · intro e u step
    obtain ⟨instr, _, _, parsed, _, event, next⟩ := step
    have same := Option.some.inj (parsed.symm.trans parse)
    cases same
    exact ⟨event.trans ev, next.trans stepped⟩

theorem linux_equal : LinuxExpected :=
  Quic.AppendIn.completed _ TlsAppend.X86_64.linux_aligned_equal (checked .linux)

theorem macos_equal : MacosExpected :=
  Quic.AppendIn.completed _ TlsAppend.X86_64.macos_aligned_equal (checked .macos)

theorem windows_equal : WindowsExpected :=
  Quic.AppendIn.completed _ TlsAppend.X86_64.windows_aligned_equal (checked .windows)

end Quic.AppendIn.X86_64
