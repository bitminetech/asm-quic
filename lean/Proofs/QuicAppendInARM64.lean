import Expected.QuicAppendInARM64
import Proofs.QuicAppendInBaseline
import Proofs.QuicTlsAppendARM64Aligned

namespace Quic.AppendIn.ARM64

open Arm64 Quic.TlsAppend
open Quic.TlsAppend.ARM64 (OS)

private theorem tailView (os : OS) (i : Invocation os.profile) (s : TlsAppend.ARM64.State) :
    View (target os) i s (atLeaf (os := os) i s) := by
  have frame (t) (h : TlsAppend.ARM64.frame (atLeaf (os := os) i s) t) : TlsAppend.ARM64.frame s t := by
    obtain ⟨registers, core, perm, extent, outside⟩ := h
    refine ⟨registers, ?_, perm, extent, outside⟩
    exact congrArg (fun cpu : Arm64.State => {cpu with pc := s.cpu.pc}) core
  refine ⟨rfl, rfl, rfl, frame, ?_⟩
  intro t h
  exact ⟨h.1, h.2.1, h.2.2.1, frame t h.2.2.2⟩

private theorem checked (os : OS) : CheckedTail (target os) := by
  intro i s entry
  let q := atLeaf (os := os) i s
  have h : Ready os i s := entry.ready
  have live : s.cpu.status = .Running := by
    obtain ⟨_, _, _, body⟩ := h.leaf.body
    exact body.live
  let inst : Instr := .b (-17680)
  have parse : (program i.wrapper.actualEntry).fetchMem s.cpu.mem s.cpu.pc = some inst := by
    rw [h.pc]
    unfold Program.fetchMem
    change (if false then none else if _ then none else if !_ then none else _) = _
    simp only [Bool.false_eq_true, if_false, h.aligned, h.exec, Bool.not_true, h.word]
    decide +kernel
  have dest : s.cpu.pc + (-17680#64) = i.leaf.actualEntry := by
    rw [h.pc, ← destination_of_tail i]
    cases os <;> rfl
  have stepped : {s with cpu := (program i.wrapper.actualEntry).evalInst inst s.cpu} = q := by
    change {s with cpu := s.cpu.setPC (s.cpu.pc + (-17680#64))} = _
    rw [dest]
    rfl
  have ev : TlsAppend.ARM64.observe inst s.cpu = headEvent i := by
    change TlsAppend.Access.mk s.cpu.pc 4 none none = _
    rw [h.pc]
    cases os <;> rfl
  refine ⟨q, ⟨inst, (fun same => first_return entry (h.pc.symm.trans same)), live, parse, ev.symm, stepped.symm⟩,
    h.leaf, tailView os i s, ?_⟩
  intro e u step
  obtain ⟨instr, _, _, parsed, event, next⟩ := step
  have same := Option.some.inj (parsed.symm.trans parse)
  cases same
  exact ⟨event.trans ev, next.trans stepped⟩

theorem linux_equal : LinuxExpected :=
  Quic.AppendIn.completed _ TlsAppend.ARM64.linux_aligned_equal (checked .linux)

theorem macos_equal : MacosExpected :=
  Quic.AppendIn.completed _ TlsAppend.ARM64.macos_aligned_equal (checked .macos)

theorem windows_equal : WindowsExpected :=
  Quic.AppendIn.completed _ TlsAppend.ARM64.windows_aligned_equal (checked .windows)

end Quic.AppendIn.ARM64
