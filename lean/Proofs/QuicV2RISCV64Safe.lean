import Proofs.RISCV64RegisterPresence
import Proofs.QuicV2RISCV64World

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

instance changedDec (r : Register) : Decidable (changed r) := by
  unfold changed ScratchRegister
  infer_instance

def Kept (g : Guest) (m : RAMMachine) :=
  ∀ i < 13, g.word m (slot g (8 * i)) = g.saved i

structure Safe (g : Guest) (m : RAMMachine) : Prop extends Frame g m where
  sp : m.regs.get? .x2 = some g.fp
  kept : Kept g m
  untouched : MemoryFrame g m 0
  present : RetainsRegs g.s m

theorem Safe.set (f : Safe g m) (r : Register) (v : RegisterType r)
    (ok : changed r) (other : r ≠ .x2) : Safe g (put m r v) := by
  refine ⟨f.toFrame.set r v ok,?_,f.kept,f.untouched,f.present.set _ _⟩
  rw [read_put_other _ _ _ _ (Ne.symm other),f.sp]

theorem Safe.write (f : Safe g m) (h : Grants g) {i : Nat} (hi : 13 ≤ i) (hle : i < 20) (v : Address) :
    Safe g (store g m i v) := by
  refine ⟨f.toFrame.write h hle v,?_,?_,f.untouched.write h hle v,f.present.wordStore _ _⟩
  · unfold store
    rw [wordRegs,f.sp]
  · intro j hj
    rw [storeOther h hle (by omega) (by omega),f.kept _ hj]

theorem savedKept (h : Grants g) (n : Nat) (hn : n ≤ 13) :
    ∀ i < n, g.word (saveState g.s g.base g.stack (savePhys g) g.saved n) (slot g (8 * i)) = g.saved i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    change g.word (store g (saveState g.s g.base g.stack (savePhys g) g.saved n) n (g.saved n))
      (slot g (8 * i)) = _
    by_cases eq : i = n
    · subst i; exact storeAt h (by omega) _
    · rw [storeOther h (by omega) (by omega) (by omega),ih (by omega) i (by omega)]

theorem savedRegs (g : Guest) (r : Register) (pc : r ≠ .PC) (npc : r ≠ .nextPC) (sp : r ≠ .x2) :
    (saved g).regs.get? r = g.s.regs.get? r := by
  unfold saved
  generalize 13 = n
  induction n with
  | zero =>
    simp (disch := assumption) only [saveState,afterAllocation,read_put_other]
  | succ n ih =>
    simp (disch := assumption) only [saveState,afterSave,read_put_other,wordRegs,ih]

theorem savedRetains (g : Guest) : RetainsRAM g.s (saved g) := by
  unfold saved
  generalize 13 = n
  induction n with
  | zero => exact RetainsRAM.refl g.s
  | succ n ih =>
    exact ih.trans (RetainsRAM.patchWordRAM (saveState g.s g.base g.stack (savePhys g) g.saved n)
      (savePhys g n) (g.saved n))

theorem savedPresent (g : Guest) : RetainsRegs g.s (saved g) := by
  unfold saved
  generalize 13 = n
  induction n with
  | zero => exact ((((RetainsRegs.refl g.s).set _ _).set _ _).set _ _)
  | succ n ih => exact ((ih.set _ _).wordStore _ _).set _ _

theorem safeStart (h : Grants g) : Safe g (saved g) := by
  obtain ⟨_,_,sp,ram⟩ := save_chain_equal _ _ _ _ _ h.initialSave
  have outside : MemoryFrame g (saved g) 0 := by
    intro k hk
    apply ram
    intro i hi j hj
    rw [← show g.phys (slot g (8 * i+j)) = savePhys g i + BitVec.ofNat 64 j from h.contig (by omega) hj]
    exact hk.1 _ (by omega)
  refine ⟨⟨fun r hr => savedRegs g r ?_ ?_ ?_,(fun k hk => outside k ⟨hk.1,by intro j hj; omega⟩),savedRetains g⟩,
    sp,savedKept h 13 (by decide),outside,savedPresent g⟩ <;> intro e <;> subst r <;> exact hr (by decide)

theorem safeLoad (h : Grants g) (f : Frame g m) {p off : Address} (reg : regidx)
    (src : (rX_bits reg).run m = .ok p m)
    (ok : readable g (p+off) 8) (aligned : (p+off).toNat % 8 = 0) :
    (vmem_read reg off 8 (.Load .Data) false false false).run m = .ok (.Ok (g.word m (p+off))) m := by
  obtain ⟨ram,unmasked⟩ := h.read _ f _ _ ok
  obtain ⟨mode,grant⟩ := h.mode _ f
  exact registerWordRead reg src unmasked g.status mode ((f.regs _ (by decide)).trans h.statusReg)
    h.mp ((f.regs _ (by decide)).trans h.privilege) grant ram aligned

end Quic.V2.RISCV64
