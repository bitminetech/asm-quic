import Proofs.QuicTlsHashARM64RestoreRegs
import Proofs.QuicTlsHashARM64Restore
import Proofs.QuicReseedARM64Back
namespace Quic.Reseed.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}

theorem savedWord (h : Back s t base) {k : Nat} (fit : k < 12) :
    t.mem.read64 (slot (saved s) k) = (savedMemory s (saved s) 6).read64 (slot (saved s) k) := by
  apply read64_agrees
  intro i hi
  rw [show slot (saved s) k + BitVec.ofNat 64 i = offset (saved s) (8*k+i) from plus _ _ _]
  exact h.slots _ (by omega)

theorem savedPairRead (h : Back s t base) (k : Nat) (fit : k < 6) :
    t.mem.read64 (slot (saved s) (2*k)) = s.readReg64 (saveOrder k).1 ∧
    t.mem.read64 (slot (saved s) (2*k+1)) = s.readReg64 (saveOrder k).2 := by
  rw [savedWord h (by omega),savedWord h (by omega)]
  exact saved_pair _ _ 6 (by decide) fit

theorem Back.code (h : Back s t base) (e : Entry base delta s) :
    ∀ i < 132, t.mem.cells (offset base i) = s.mem.cells (offset base i) :=
  fun i hi => h.outside _ (e.codeFree i hi).1 (e.codeFree i hi).2

theorem Back.image (h : Back s t base) (e : Entry base delta s) : RestoreImage (base+64) t.mem := by
  constructor
  · rw [BitVec.add_assoc];exact fetch e 26 (by decide) (dec26 e) (h.code e)
  · rw [BitVec.add_assoc];exact fetch e 27 (by decide) (dec27 e) (h.code e)
  · rw [BitVec.add_assoc];exact fetch e 28 (by decide) (dec28 e) (h.code e)
  · rw [BitVec.add_assoc];exact fetch e 29 (by decide) (dec29 e) (h.code e)
  · rw [BitVec.add_assoc];exact fetch e 30 (by decide) (dec30 e) (h.code e)
  · rw [BitVec.add_assoc];exact fetch e 31 (by decide) (dec31 e) (h.code e)
  · rw [BitVec.add_assoc];exact fetch e 32 (by decide) (dec32 e) (h.code e)

theorem pop (e : Entry base delta s) (h : Back s t base) :
    Path base delta t [⟨base+100,4,[]⟩] (op25 t) := by
  have f := fetch e 25 (by decide) (dec25 e) (h.code e)
  rw [show offset base (4*25) = t.pc from h.pc.symm] at f
  rw [show (⟨base+100,4,[]⟩ : Event) = observe t 25 by simp [observe,h.pc]]
  refine .next (k:=25) (by decide) h.pc h.live f ?_
  rw [op25_eq]
  exact .done _

theorem restore (e : Entry base delta s) (h : Back s t base) :
    ∃ out, ObservedReplay (wrapper base delta) (op25 t)
      (restoreTrace (base+64) (saved s) (s.readReg64 .lr)) out ∧
      out.pc = s.readReg64 .lr ∧ out.status = .Running ∧ out.sp = s.sp ∧
      (∀ i : Fin 11, out.readReg64 (.gpr (BitVec.ofNat 5 (19+i.val))) =
        s.readReg64 (.gpr (BitVec.ofNat 5 (19+i.val)))) ∧ out.mem = t.mem := by
  let d := op25 t
  have sp : d.sp = saved s := by
    change t.sp+96 = _
    rw [h.sp,block,saved,BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have al : d.spAligned = true := aligned (by
    rw [sp,savedNat e]
    have := spMod e
    have := e.room
    omega)
  have g : ∀ n : Nat, n < 12 → d.mem.canRead (d.sp + BitVec.ofNat 64 (8*n)) 8 = true := by
    intro n hn
    rw [sp]
    exact h.rights.readable _ _ (e.saveR n hn)
  have pc : d.pc = base+64+40 := by
    change t.pc+4 = _
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  let out := restoreFull (base+64) d
  obtain ⟨_,mem,stack,status,ret⟩ := full_restore (base+64) d al g
  have lr : out.pc = s.readReg64 .lr := by
    refine ret.trans ?_
    rw [sp]
    exact (savedPairRead h 0 (by decide)).2
  have log := restore_observed (base+64) d al g h.live pc (h.image e)
  rw [sp,lr] at log
  refine ⟨out,replay log,lr,status.trans h.live,?_,?_,mem⟩
  · rw [stack,sp,saved,BitVec.sub_add_cancel]
  intro i
  by_cases last : i.val = 10
  · rw [last]
    refine (restore_frame_pointer (base+64) d al g).trans ?_
    rw [sp]
    have fp := (savedPairRead h 0 (by decide)).1
    rw [show slot (saved s) (2*0) = saved s from BitVec.add_zero _] at fp
    exact fp
  refine (restore_saved_register (base+64) d al g i.val (by omega)).trans ?_
  rw [sp]
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (savedPairRead h 1 (by decide)).1
  · exact (savedPairRead h 1 (by decide)).2
  · exact (savedPairRead h 2 (by decide)).1
  · exact (savedPairRead h 2 (by decide)).2
  · exact (savedPairRead h 3 (by decide)).1
  · exact (savedPairRead h 3 (by decide)).2
  · exact (savedPairRead h 4 (by decide)).1
  · exact (savedPairRead h 4 (by decide)).2
  · exact (savedPairRead h 5 (by decide)).1
  · exact (savedPairRead h 5 (by decide)).2

end Quic.Reseed.ARM64
