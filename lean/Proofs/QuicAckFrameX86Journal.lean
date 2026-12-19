import Proofs.QuicAckFrameX86Admit

namespace Quic.AckFrame.X86_64

open X86
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {v : Varint}


open Quic.Put24.Contract (Profile)

/-- The callee theorem identifies the complete observed trace by these public
    inputs. Any two witnesses for this predicate have the same trace. -/
def Reports (p : Profile) (b : Buffers) (ret : Address) (v : Varint) (log : CallLog) :=
  ∃ s : Cpu, Vput.X86_64.Entry (b.child .put) s ∧
    s.regs.rdi = b.work p ∧
    s.regs.rsi = b.cap p ∧
    s.regs.rdx = b.out p ∧
    s.regs.rsp = b.childSP p ∧
    s.mem.readSize .q s.regs.rsp = ret ∧
    Vput.X86_64.value s = number v ∧ Vput.X86_64.available s = 8 ∧
    (Vput.X86_64.final (b.child .put) s).map Prod.snd = some log

noncomputable def putLog (p : Profile) (b : Buffers) (ret : Address) (v : Varint) :=
  Classical.epsilon (Reports p b ret v)

theorem Reports.unique {p : Profile} {b : Buffers} {ret : Address} {log : CallLog}
    (h : Reports p b ret v log) : log = putLog p b ret v := by
  have u : Reports p b ret v (putLog p b ret v) := Classical.epsilon_spec (Exists.intro log h)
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

theorem putCoverage {os : OS} {d : Load os.profile} {es : CallLog}
    (grant : PutLoaded os d s) (ran : Vput.X86_64.final d.actualEntry s = some (t,es)) :
    Vput.X86_64.ObservationsAllowed d.actualEntry s es ∧ Vput.X86_64.fuel s ≤ charge es := by
  cases os
  · have checked := Vput.X86_64.linux_equal
    exact ⟨checked.memoryBounds.2 d s t es grant ran,
      Nat.le_trans (checked.terminationAndBounds.2 s) (by unfold charge; decide)⟩
  · have checked := Vput.X86_64.macos_equal
    exact ⟨checked.memoryBounds.2 d s t es grant ran,
      Nat.le_trans (checked.terminationAndBounds.2 s) (by unfold charge; decide)⟩
  · have checked := Vput.X86_64.windows_equal
    exact ⟨checked.memoryBounds.2 d s t es grant ran,
      Nat.le_trans (checked.terminationAndBounds.2 s) (by unfold charge; decide)⟩

theorem Prepared.execute (h : Prepared a k v s) (e : Loaded l a) (z : Environment a) :
    let log := putLog os.profile a.b (continuation (a.calls k)) v
    ∃ t, Route engine os.profile a.b (children a) [.nested .put log] s t ∧
      Vput.X86_64.final (a.b.child .put) s = some (t,log) := by
  intro log
  have entry := h.core e z
  rw [e.bound.child k] at entry
  obtain ⟨⟨u,es⟩,ran⟩ := Option.isSome_iff_exists.mp
    (Vput.X86_64.equal.terminationAndBounds _ _ entry)
  obtain ⟨num,len⟩ := h.data e
  have report : Reports os.profile a.b (continuation (a.calls k)) v es :=
    ⟨s,entry,h.arg,h.cap,h.out,h.sp,h.link,num,len,by rw [ran];rfl⟩
  have eq : es = log := report.unique
  rw [eq] at ran
  have grant := h.granted e z
  have r := ran
  rw [← e.bound.child k] at r
  have cov := putCoverage (os := os) grant r
  rw [e.bound.child k] at cov
  refine ⟨u,.call .put (congrArg some h.pc) ⟨log,ran⟩ ⟨k,grant,ran,cov⟩ ?_,ran⟩
  rintro t ⟨other,last⟩
  exact congrArg Prod.fst (Option.some.inj (ran.symm.trans last))

end Quic.AckFrame.X86_64
