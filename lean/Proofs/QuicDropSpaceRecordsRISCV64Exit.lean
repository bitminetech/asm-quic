import Expected.QuicDropSpaceRecordsRISCV64Baseline
import Proofs.QuicDropSpaceRecordsRISCV64Restore
import Proofs.QuicDropSpaceRecordsRISCV64Tidy

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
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


theorem savedRegChanged (i : Fin 13) : changed (restoreRegister i) :=
  (show ∀ j : Fin 13, changed (restoreRegister j) from by decide +kernel) i

theorem keptOutside (r : Register) (hr : ¬ changed r) :
    r ≠ .PC ∧ r ≠ .nextPC ∧ r ≠ .x2 ∧ ∀ i : Fin 13, r ≠ restoreRegister i := by
  refine ⟨?_,?_,?_,?_⟩
  · intro e;subst r;exact hr (by decide)
  · intro e;subst r;exact hr (by decide)
  · intro e;subst r;exact hr (by decide)
  · intro i e; subst r; exact hr (savedRegChanged i)

theorem reloadFrame (f : Frame g m) (n : Nat) :
    Frame g (restoreState m g.base g.saved n) := by
  refine ⟨?_,?_,?_⟩
  · intro r hr
    obtain ⟨pc,next,_,kept⟩ := keptOutside r hr
    rw [load_kept _ _ _ _ pc next _ (fun i _ => kept i),f.regs r hr]
  · intro j hj
    rw [load_memory,f.ram _ hj]
  · intro i hi;rw [load_memory];exact f.retains i hi

theorem unwindFrame (f : Frame g m) : Frame g (unwound g m) :=
  (((reloadFrame f 13).set .nextPC _ (by decide)).set .x2 _ (by decide)).set .PC _ (by decide)

theorem restoreFrame (f : Frame g m) : Frame g (finish g m) :=
  (((unwindFrame f).set .nextPC _ (by decide)).set .nextPC _ (by decide)).set .PC _ (by decide)

theorem restoreFetch (h : Grants g) (f : Frame g m) (i : Fin 15)
    (pc : m.regs.get? .PC = some (restorePC g.base i.val)) : RestoreFetch m g.base i.val := by
  have even := h.even (108 + i.val) (by omega)
  rw [show 2*(108 + i.val) = restoreOffset i.val by unfold restoreOffset;omega] at even
  have grant := h.instruction _ f _ (List.getElem_mem (restoreSiteBound i))
  change InitialFetchGranules _ _ (relativeAddress g.base (restoreSite i).offset)
    (halfword (restoreSite i).offset) (halfword ((restoreSite i).offset+2)) at grant
  rw [(exactOffset i).1] at grant
  exact ⟨pc,even,h.zca _ f,h.landing _ f,_,grant⟩

theorem entryEnd (h : Grants g) (e : Exit g m) : RestoreEntry m g.base g.fp g.resume g.saved := by
  have pc (n : Nat) (hn : n ≤ 13) :
      (restoreState m g.base g.saved n).regs.get? .PC = some (restorePC g.base n) := by
    cases n with
    | zero => exact e.pc
    | succ i =>
      rw [restoreState,dif_pos (show i < 13 by omega)]
      exact read_put _ _ _
  have ra : g.saved 0 = g.resume := by
    have eq := h.original 0
    change g.s.regs.get? .x1 = some (g.saved 0) at eq
    exact Option.some.inj (eq.symm.trans h.ra)
  have uf := unwindFrame e.toFrame
  have ret : Frame g (restoreBefore (unwound g m) g.base 14) := uf.set _ _ (by decide)
  refine ⟨e.sp,ra,h.linkEven,fun i => restoreFetch h (reloadFrame e.toFrame i.val)
      ⟨i.val,by omega⟩ (pc _ (by omega)),?_,
    restoreFetch h (reloadFrame e.toFrame 13) 13 (pc _ (by decide)),
    restoreFetch h uf 14 (read_put _ _ _),h.zca _ ret,h.landing _ ret⟩
  intro i
  let q := restoreBefore (restoreState m g.base g.saved i.val) g.base i.val
  have fq : Frame g q := (reloadFrame e.toFrame i.val).set _ _ (by decide)
  have sp : q.regs.get? .x2 = some g.fp := (read_put_other _ _ _ _ (by decide)).trans
    ((load_kept m g.base g.saved .x2 (by decide) (by decide) i.val
      (fun j _ => Ne.symm (restoreDistinct j).2.2.1)).trans e.sp)
  have hi : i.val < 16 := by omega
  have read := safeLoad h fq (off := BitVec.ofNat 64 (8 * i.val)) (rx 2) (x2 sp)
    ⟨rfl,.inl (.inl ⟨i.val,hi,rfl⟩)⟩ (h.align hi)
  have value : g.word q (g.fp+BitVec.ofNat 64 (8 * i.val)) = g.saved i.val := by
    rw [← e.kept i.val i.isLt]
    apply wordSame
    intro j hj
    have eq : q.mem = m.mem := load_memory _ _ _ _
    unfold Guest.read
    rw [eq]
  rw [value] at read
  exact read

end Quic.DropSpaceRecords.RISCV64
