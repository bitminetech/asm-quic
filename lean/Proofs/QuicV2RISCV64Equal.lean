import Proofs.QuicV2RISCV64Exit
import Proofs.QuicV2RISCV64Cost
import Proofs.QuicV2Baseline

noncomputable section
namespace Quic.V2.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress wireBytes)
open Quic.Put24.Contract (Load)
open Registered (Public)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}


theorem restoreUntil (h : Grants g) (e : RestoreEntry m g.base g.fp g.resume g.saved) :
    Until g m (finish g m) := by
  obtain ⟨steps,up,ret,_⟩ := restore_equal _ _ _ _ _ e
  have walk (i : Nat) (hi : i ≤ 13) : Until g m (restoreState m g.base g.saved i) := by
    induction i with
    | zero => exact .done _
    | succ i ih =>
      let j : Fin 13 := ⟨i,by omega⟩
      exact (ih (by omega)).trans (afterBody h (i := i) (by omega) (e.fetch j).atPC (steps j))
  exact ((walk 13 (by decide)).trans (afterBody h (by decide) e.deallocate.atPC up)).trans
    (afterBody h (by decide) e.returnFetch.atPC ret)

theorem abi (h : Grants g) (f : ExitFrame g m) (e : RestoreEntry m g.base g.fp g.resume g.saved) :
    ABI g (finish g m) := by
  obtain ⟨_,_,_,pc,sp,restored,_⟩ := restore_equal _ _ _ _ _ e
  have original : (finish g m).regs.get? .x2 = some g.stack := by
    rw [show g.fp + 160 = g.stack by unfold Guest.fp frameStack;bv_omega] at sp
    exact sp
  refine ⟨pc,original,?_⟩
  intro r hr
  by_cases same : r = .x2
  · subst r; exact original.trans h.sp.symm
  by_cases hit : ∃ i : Fin 13, r = restoreRegister i
  · obtain ⟨i,rfl⟩ := hit
    exact (restored i).trans (h.original i).symm
  apply (restoreFrame f).regs
  rintro (scratch|changed)
  · exact hr scratch
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at changed
    rcases changed with q|q|q|q|q|q|q|q|q|q|q|q|q|q
    · exact hit ⟨0,q⟩
    · exact same q
    · exact hit ⟨1,q⟩
    · exact hit ⟨2,q⟩
    · exact hit ⟨3,q⟩
    · exact hit ⟨4,q⟩
    · exact hit ⟨5,q⟩
    · exact hit ⟨6,q⟩
    · exact hit ⟨7,q⟩
    · exact hit ⟨8,q⟩
    · exact hit ⟨9,q⟩
    · exact hit ⟨10,q⟩
    · exact hit ⟨11,q⟩
    · exact hit ⟨12,q⟩

theorem matchesEnd (h : Grants g) (e : Exit g m) (r : RestoreEntry m g.base g.fp g.resume g.saved) :
    Registered.Matches model (⟨g,h⟩ : { g : Guest // Grants g }) (finish g m) := by
  obtain ⟨_,_,_,_,_,_,status,mem⟩ := restore_equal _ _ _ _ _ r
  change (finish g m).mem = m.mem at mem
  change (finish g m).regs.get? .x10 = m.regs.get? .x10 at status
  have frame (n : Nat) (f : MemoryFrame g m n) : MemoryFrame g (finish g m) n := by
    intro i hi
    rw [mem,f _ hi]
  have read (a : Address) : g.read (finish g m) a = g.read m a := by
    unfold Guest.read
    rw [mem]
  have word (a : Address) : g.word (finish g m) a = g.word m a :=
    wordSame fun _ _ => read _
  unfold Registered.Matches
  change (match result g.input with
    | .ok v => (finish g m).regs.get? .x10 = some 0 ∧ Published g (finish g m) v
    | .error code => code = 2 ∧ (finish g m).regs.get? .x10 = some 2 ∧ Unchanged g (finish g m))
  rcases e.resultOK with ⟨bad,ret,f,unchanged⟩|⟨v,ok,ret,f,x,y,n⟩
  · rw [bad]
    exact ⟨rfl,status.trans ret,frame 0 f,fun i hi => (read _).trans (unchanged i hi)⟩
  · rw [ok]
    exact ⟨status.trans ret,frame 24 f,(word _).trans x,(word _).trans y,(word _).trans n⟩

theorem restoredPresent (e : ExitFrame g m) : RetainsRegs g.s (finish g m) := by
  have walk (n : Nat) : RetainsRegs g.s (restoreState m g.base g.saved n) := by
    induction n with
    | zero => exact e.present
    | succ n ih =>
      rw [restoreState]
      split
      · exact ((ih.set _ _).set _ _).set _ _
      · exact ih
  have unwind : RetainsRegs g.s (unwound g m) :=
    (((walk 13).set _ _).set _ _).set _ _
  exact ((unwind.set _ _).set _ _).set _ _

theorem returnedFrame (a : {g : Guest // Grants g}) {t : RAMMachine}
    (first : Registered.Returned model a t) : Frame a.val t ∧ RetainsRegs a.val.s t := by
  obtain ⟨g,h⟩ := a
  obtain ⟨m,chain,e⟩ := body h
  have r := entryEnd h e
  have returns := abi h e.toExitFrame r
  have path : Registered.Returned model (⟨g,h⟩ : {g : Guest // Grants g}) (finish g m) :=
    ⟨((prologueUntil h).trans (chain.untilReturn h)).trans (restoreUntil h r),returns.1⟩
  have eq : finish g m = t := Quic.SetLossTimer.RFC9002.First.unique path first
  subst t
  exact ⟨restoreFrame e.toExitFrame,restoredPresent e.toExitFrame⟩

theorem returnedRegisters (a : {g : Guest // Grants g}) {t : RAMMachine}
    (first : Registered.Returned model a t) : RetainsRegs a.val.s t :=
  (returnedFrame a first).2

#print axioms returnedFrame

theorem total : Registered.Total model := by
  change ∀ a : { g : Guest // Grants g }, ∃ t es, Registered.Witness model a t es
  rintro ⟨g,h⟩
  obtain ⟨m,chain,e⟩ := body h
  have r := entryEnd h e
  have returns := abi h e.toExitFrame r
  obtain ⟨steps,up,ret,_⟩ := restore_equal _ _ _ _ _ r
  refine ⟨finish g m,plan g.key,
    ⟨((prologueUntil h).trans (chain.untilReturn h)).trans (restoreUntil h r),returns.1⟩,
    ⟨(save_chain_equal _ _ _ _ _ h.initialSave).1,m,bodyPlan g.key,rfl,chain,rfl,r,steps,up,ret⟩,
    rfl,bound g.key ?_ ?_,h.owned,returns,matchesEnd h e r⟩
  · change Quic.Vget.width g.n (g.read g.s) g.wire ≤ 8
    unfold Quic.Vget.width
    split
    · decide
    · exact (Quic.Vget.width_bounds _).2
  · simp only [Guest.key,Registered.publicKey]
    split
    · exact (Quic.Vget.width_bounds _).2
    · decide

theorem linux_equal : LinuxExpected :=
  Registered.complete model Quic.Vget.RISCV64.linux_equal total

#print axioms returnedRegisters
#print axioms linux_equal

end Quic.V2.RISCV64
