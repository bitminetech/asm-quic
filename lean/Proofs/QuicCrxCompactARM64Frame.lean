import Proofs.QuicCrxCompactARM64Count

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192

theorem frameTrans {s t u : State} (a : frame s t) (b : frame t u) : frame s u := by
  refine ⟨fun r h => (b.1 r h).trans (a.1 r h), ?_, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩
  have rename := congrArg (fun cpu : CPU =>
    {cpu with regs := s.cpu.regs, pc := s.cpu.pc, pstate := s.cpu.pstate, mem := s.cpu.mem}) b.2.1
  exact rename.trans a.2.1

theorem frameReg {s t : State} (f : frame s t) (i : BitVec 5) (saved : 9 < i.toNat) :
    reg t.cpu i = reg s.cpu i := by
  simp only [State.readReg64]
  rw [f.1 i saved]

theorem frameOfReg {s t : State}
    (regs : ∀ r : BitVec 5, 9 < r.toNat → reg t.cpu r = reg s.cpu r)
    (r31 : t.cpu.regs.read 31#5 = s.cpu.regs.read 31#5)
    (shell : {t.cpu with regs := s.cpu.regs, pc := s.cpu.pc, pstate := s.cpu.pstate, mem := s.cpu.mem} = s.cpu)
    (perms : t.cpu.mem.perm = s.cpu.mem.perm) (out : t.outside = s.outside) : frame s t := by
  refine ⟨?_, shell, perms, out⟩
  intro r saved
  by_cases special : r = 31#5
  · subst r
    exact r31
  · simpa [State.readReg64, special] using regs r saved

theorem bodyAway {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) : ∀ i : Fin words.length, site l.actualEntry i.val ≠ resume l := by
  intro i same
  have g := entry.2.1
  apply g.resumeSeparate
  change (codeLoan (linkedImage os.profile) (key l s)).Contains (resume l)
  rw [← same]
  have valid := g.readValid (codeLoan (linkedImage os.profile) (key l s)) (by simp [reads, machine])
  have size : (codeLoan (linkedImage os.profile) (key l s)).size = 288 := by cases os <;> rfl
  have bound : i.val < 72 := i.isLt
  exact fitContains (offsetFits _ valid (4 * i.val) 4 (by omega) (by decide) .fetch)

end Quic.CrxCompact.ARM64
