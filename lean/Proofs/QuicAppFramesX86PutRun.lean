import Proofs.QuicVputX86_64Baseline
import Proofs.QuicAppFramesBinding
import Expected.QuicAppFramesX86PutCall
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesX86GateImage
import Proofs.QuicAppFramesX86Admission

namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {j : Field} {t : Cpu}

/-- The callee theorem identifies the complete observed trace by these public
    inputs. Any two witnesses for this predicate have the same trace. -/
def PutReports (p : Profile) (b : Buffers) (ret : Address) (j : Field) (log : PutLog) :=
  ∃ s : Cpu, Vput.X86_64.Entry (b.child .varint) s ∧
    s.regs.rdi = Field.input p b ∧
    s.regs.rsi = Field.cap p b ∧
    s.regs.rdx = Field.out p b ∧
    s.regs.rsp = childSP p b ∧
    s.mem.readSize .q s.regs.rsp = ret ∧
    Vput.X86_64.value s = (j.number b.q).toBitVec ∧ Vput.X86_64.available s = 8 ∧
    (Vput.X86_64.final (b.child .varint) s).map Prod.snd = some log

noncomputable def putLog (p : Profile) (b : Buffers) (ret : Address) (j : Field) :=
  Classical.epsilon (PutReports p b ret j)

theorem PutReports.unique {p : Profile} {b : Buffers} {ret : Address} {log : PutLog}
    (h : PutReports p b ret j log) : log = putLog p b ret j := by
  have u : PutReports p b ret j (putLog p b ret j) := Classical.epsilon_spec (Exists.intro log h)
  obtain ⟨s,sentry,sarg,scap,sout,ssp,slink,snum,slen,srun⟩ := h
  obtain ⟨t,tentry,targ,tcap,tout,tsp,tlink,tnum,tlen,trun⟩ := u
  have same := Vput.X86_64.equal.publicControlAndAddresses _ _ s t sentry tentry
    ⟨rfl,
     sarg.trans targ.symm,
     scap.trans tcap.symm,
     sout.trans tout.symm,
     ssp.trans tsp.symm,
     slink.trans tlink.symm,
     congrArg Vput.widthClass (snum.trans tnum.symm),
     slen.trans tlen.symm⟩
  exact Option.some.inj (srun.symm.trans (same.trans trun))

theorem putCoverage {os : OS} {d : Load os.profile} {es : PutLog}
    (grant : PutLoaded os d s) (ran : Vput.X86_64.final d.actualEntry s = some (t,es)) :
    Vput.X86_64.ObservationsAllowed d.actualEntry s es ∧ Vput.X86_64.fuel s ≤ 62 := by
  cases os
  · have checked := Vput.X86_64.linux_equal
    exact ⟨checked.memoryBounds.2 d s t es grant ran,
      Nat.le_trans (checked.terminationAndBounds.2 s) (by decide)⟩
  · have checked := Vput.X86_64.macos_equal
    exact ⟨checked.memoryBounds.2 d s t es grant ran,
      Nat.le_trans (checked.terminationAndBounds.2 s) (by decide)⟩
  · have checked := Vput.X86_64.windows_equal
    exact ⟨checked.memoryBounds.2 d s t es grant ran,
      Nat.le_trans (checked.terminationAndBounds.2 s) (by decide)⟩

theorem runPut (e : Loaded l a) (ring : Load os.profile) (rest : Children Cpu)
    (grant : PutLoaded os (a.calls (j.site os.profile)) s)
    (pc : engine.pc s = some (a.b.child .varint))
    (arg : s.regs.rdi = Field.input os.profile a.b) (cap : s.regs.rsi = Field.cap os.profile a.b)
    (out : s.regs.rdx = Field.out os.profile a.b) (sp : s.regs.rsp = childSP os.profile a.b)
    (link : s.mem.readSize .q s.regs.rsp = continuation (a.calls (j.site os.profile)))
    (num : Vput.X86_64.value s = (j.number a.b.q).toBitVec)
    (len : Vput.X86_64.available s = 8) :
    let log := putLog os.profile a.b (continuation (a.calls (j.site os.profile))) j
    ∃ t, Route engine os.profile a.b (gateChildren a ring (varintChildren a rest))
      [.nested .varint (.inr (.inl log))] s t ∧
      Vput.X86_64.final (a.b.child .varint) s = some (t,log) := by
  intro log
  have entry : Vput.X86_64.Entry (a.calls (j.site os.profile)).actualEntry s := by
    cases os <;> exact grant.core
  rw [← j.target e.located] at entry
  obtain ⟨⟨u,es⟩,ran⟩ := Option.isSome_iff_exists.mp
    (Vput.X86_64.equal.terminationAndBounds _ _ entry)
  have report : PutReports os.profile a.b (continuation (a.calls (j.site os.profile))) j es :=
    ⟨s,entry,arg,cap,out,sp,link,num,len,by rw [ran];rfl⟩
  have eq : es = log := report.unique
  rw [eq] at ran
  have r := ran
  rw [j.target e.located] at r
  have cov := putCoverage (os := os) grant r
  rw [← j.target e.located] at cov
  refine ⟨u,.call .varint (Field.present _) pc ⟨log,ran⟩ ⟨j,grant,ran,cov⟩ ?_,ran⟩
  rintro t ⟨other,last⟩
  exact congrArg Prod.fst (Option.some.inj (ran.symm.trans last))

end Quic.AppFrames.X86_64
