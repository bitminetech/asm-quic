import Proofs.QuicDropSpaceRecordsRISCV64Exit
import Proofs.QuicDropSpaceRecordsRISCV64Path

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress)
open Quic.Put24.Contract (Load)
open Registered (Public Input Loan Buffers Loaded Valid Mirrors Fits)
set_option maxRecDepth 50000
set_option maxHeartbeats 3200000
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

theorem abi (h : Grants g) (f : Frame g m) (e : RestoreEntry m g.base g.fp g.resume g.saved) :
    ABI g (finish g m) := by
  obtain ⟨_,_,_,pc,sp,restored,_⟩ := restore_equal _ _ _ _ _ e
  have original : (finish g m).regs.get? .x2 = some g.stack := by
    rw [show g.fp + 128 = g.stack by unfold Guest.fp frameStack;bv_omega] at sp
    exact sp
  refine ⟨pc,original,?_,(restoreFrame f).retains⟩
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

theorem Route.untilReturn {es : List TraceEvent} (path : Route g m es t) (h : Grants g) : Until g m t := by
  induction path with
  | setup _ => exact prologueUntil h
  | body run => exact run.untilReturn h
  | restore r _ _ _ => exact restoreUntil h r
  | append _ _ a b => exact a.trans b

structure Done (g : Guest) (d : Bytes) (t : RAMMachine) : Prop where
  abi : ABI g t
  frame : MemoryFrame g t g.extent
  status : t.regs.get? .x10 = some 0
  state : Mirrors (g.read t) g.a.b.ram d

theorem Exit.returned (e : Exit g m) (h : Grants g) :
    ∃ t, Route g m (restores g.key) t ∧ Done g (resultData g) t := by
  have r := entryEnd h e
  obtain ⟨steps,up,ret,_,_,_,status,mem⟩ := restore_equal _ _ _ _ _ r
  change (finish g m).mem = m.mem at mem
  change (finish g m).regs.get? .x10 = m.regs.get? .x10 at status
  have read : g.read (finish g m) = g.read m := by unfold Guest.read;rw [mem]
  refine ⟨finish g m,.restore r steps up ret,abi h e.toFrame r,(restoreFrame e.toFrame).ram,status.trans e.status,?_⟩
  rw [read]
  exact e.state

end Quic.DropSpaceRecords.RISCV64
