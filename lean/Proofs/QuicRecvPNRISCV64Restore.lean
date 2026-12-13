import Proofs.QuicRecvPNRISCV64Saves
import Proofs.QuicRecvPNRISCV64Flow

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions
open Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)
open Linked (addr retPC)

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

theorem framePutOriginal {g : Guest} {s : RAMMachine} (frame : CallFrame g s)
    (r : GPR) (v : Address) (original : r.has g.machine v) : CallFrame g (r.set s v) := by
  refine ⟨?_, frame.2⟩
  intro q safe
  by_cases same : q = r.reg
  · subst q
    exact original.trans (read_put _ _ _).symm
  · rw [GPR.set, read_put_other _ _ _ _ same]
    exact frame.1 q safe

theorem restoredHead {l : Load .linuxRV} {g : Guest} {im : Image} {off width : Nat} {s : RAMMachine}
    (head : AtSite l g im off s) (r : GPR) (value : Address) (original : r.has g.machine value) :
    AtSite l g im (off + width) (afterRegister r s (addr (im.base l) off) width value) := by
  refine ⟨finalFrame (framePutOriginal (stageFrame head.frame _ _) r value original) _, ?_⟩
  rw [afterRegister, read_put, addrPlus]

theorem restoreDecode (i : Nat) (bound : i < 13) :
    184 + 2 * i ∈ Image.receiver.code.starts ∧
    Image.receiver.atInstruction (184 + 2 * i) =
      some (2, .LOAD (BitVec.ofNat 12 (8 * i),x2.number,(spilled i).number,false,8)) := by
  rcases spillCases bound with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide,rfl⟩

structure RestoreHead (l : Load .linuxRV) (g : Guest) (status : Address) (i : Nat) (s : RAMMachine) : Prop where
  atSite : AtSite l g .receiver (184 + 2 * i) s
  atFrame : x2.has s (frameBase g)
  saved : ∀ j < 13, wordSaved g s j
  restored : ∀ j < i, s.regs.get? (spilled j).reg = g.machine.regs.get? (spilled j).reg
  result : x10.has s status

theorem spillDistinct {i j : Nat} (hi : i < 13) (hj : j < 13) (diff : i ≠ j) :
    (spilled i).reg ≠ (spilled j).reg := by
  rcases spillCases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases spillCases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | contradiction | decide

theorem spillNotResult {i : Nat} (hi : i < 13) : (.x10 : Register) ≠ (spilled i).reg := by
  rcases spillCases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def restoreEvents (l : Load .linuxRV) (g : Guest) (i : Nat) : List Access :=
  (List.range i).map fun j => event (addr l.actualEntry (184 + 2 * j)) 2 (some (frameSlot g (8 * j),8))

theorem restoreOne {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) {status : Address} {i : Nat} {s : RAMMachine}
    (bound : i < 13) (head : RestoreHead l g status i s) :
    ∃ t, Fragment l g s [event (addr l.actualEntry (184 + 2 * i)) 2 (some (frameSlot g (8 * i),8))] [] t ∧
      RestoreHead l g status (i + 1) t ∧ bytesAt g t = bytesAt g s := by
  obtain ⟨value, original⟩ := spillPresent loaded i bound
  obtain ⟨notPC, notNext, notSP⟩ := spillOrdinary i bound
  obtain ⟨site, row⟩ := restoreDecode i bound
  have ptr : frameBase g + sign_extend (BitVec.ofNat 12 (8 * i)) = frameSlot g (8 * i) := (spillDecode i bound).2.2 _
  have saved := head.saved i bound value original
  have grant := frameRead loaded (8 * i) (by omega) (by omega)
  have run := loadAt loaded head.atSite x2 (spilled i) (BitVec.ofNat 12 (8 * i)) (frameBase g)
    head.atFrame (by decide) notNext site row (by rw [ptr]; exact grant)
  rw [ptr, saved] at run
  let t := afterRegister (spilled i) s (addr l.actualEntry (184 + 2 * i)) 2 value
  have next := restoredHead (width := 2) head.atSite (spilled i) value original
  rw [show 184 + 2 * i + 2 = 184 + 2*(i + 1) by omega] at next
  refine ⟨t, run, ⟨next, afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (Ne.symm notSP) head.atFrame,
    head.saved, ?_, ?_⟩, rfl⟩
  · intro j earlier
    by_cases same : j = i
    · subst j
      exact (afterRegisterKnown _ _ _ _ _ notPC).trans original.symm
    · unfold t afterRegister GPR.set stage
      obtain ⟨pc, np, _⟩ := spillOrdinary j (by omega)
      rw [read_put_other _ _ _ _ pc, read_put_other _ _ _ _ (spillDistinct (by omega) bound same),
        read_put_other _ _ _ _ np]
      exact head.restored j (by omega)
  · unfold t afterRegister GPR.set stage GPR.has
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (show x10.reg ≠ (spilled i).reg from spillNotResult bound),
      read_put_other _ _ _ _ (by decide)]
    exact head.result

theorem restoreThrough {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) {status : Address} (n : Nat) (bound : n ≤ 13)
    {s : RAMMachine} (start : RestoreHead l g status 0 s) :
    ∃ t, Fragment l g s (restoreEvents l g n) [] t ∧ RestoreHead l g status n t ∧ bytesAt g t = bytesAt g s := by
  induction n with
  | zero => exact ⟨s, .nil s, start, rfl⟩
  | succ n ih =>
    obtain ⟨q, earlierSteps, head, same⟩ := ih (by omega)
    obtain ⟨t, step, past, eq⟩ := restoreOne loaded (by omega) head
    refine ⟨t, ?_, past, eq.trans same⟩
    simpa only [restoreEvents, List.range_succ, List.map_append, List.map_cons, List.map_nil]
      using earlierSteps.append step

theorem restoredABI {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {status : Address} {s : RAMMachine} (head : RestoreHead l g status 13 s) :
    ∃ t, Fragment l g s [event (addr l.actualEntry 210) 2, event (addr l.actualEntry 212) 2] [] t ∧
      t.regs.get? .PC = some (retPC l) ∧
      (∀ r, ¬ Volatile r → t.regs.get? r = g.machine.regs.get? r) ∧
      CallFrame g t ∧ x10.has t status ∧ bytesAt g t = bytesAt g s := by
  have stack : frameBase g + sign_extend (m := 64) (128 : BitVec 12) = g.stack := by
    change g.stack - 128#64 + 128#64 = g.stack
    bv_omega
  let q := afterRegister x2 s (addr l.actualEntry 210) 2 g.stack
  have adj := addiAt (width := 2) loaded head.atSite x2 x2 128 _ head.atFrame (by decide) (by decide) (by decide) rfl
  rw [stack] at adj
  have ready : AtSite l g .receiver 212 q := head.atSite.afterRegister (width := 2) x2 g.stack (by simp [x2, Transient])
  have oldLink : x1.has s (retPC l) := (head.restored 0 (by decide)).trans loaded.atLink
  have newLink : x1.has q (retPC l) :=
    afterRegisterOther x2 x1 s _ _ _ _ (by decide) (by decide) (by decide) oldLink
  have done := returnAt (width := 2) loaded ready _ newLink (lowBit _ loaded.returnAligned) (by decide) rfl
  let t := afterJump q (addr l.actualEntry 212) (retPC l) 2
  have final : CallFrame g t :=
    finalFrame (framePut (stageFrame ready.frame _ _) .nextPC _ (by simp [Transient, ScratchRegister])) _
  have value : x10.has t status := afterJumpKnown x10 (by decide) (by decide)
    (afterRegisterOther x2 x10 s _ _ _ _ (by decide) (by decide) (by decide) head.result)
  refine ⟨t, adj.append done, read_put _ _ _, ?_, final, value,rfl⟩
  intro r keep
  have pc : r ≠ .PC := fun eq => keep (Or.inl (Or.inl eq))
  have np : r ≠ .nextPC := fun eq => keep (Or.inl (Or.inr (Or.inl eq)))
  by_cases stackReg : r = .x2
  · subst r
    exact (afterJumpKnown x2 (by decide) (by decide) (afterRegisterKnown _ _ _ _ _ (by decide))).trans loaded.atStack.symm
  by_cases transient : Transient r
  · have saved : r = .x1 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 := by
      unfold Transient at transient
      have nonScratch : ¬ ScratchRegister r := fun h => keep (Or.inl h)
      have n28 : r ≠ .x28 := fun h => keep (Or.inr (Or.inl h))
      have n29 : r ≠ .x29 := fun h => keep (Or.inr (Or.inr (Or.inl h)))
      have n30 : r ≠ .x30 := fun h => keep (Or.inr (Or.inr (Or.inr (Or.inl h))))
      have n31 : r ≠ .x31 := fun h => keep (Or.inr (Or.inr (Or.inr (Or.inr h))))
      simp only [nonScratch, stackReg, n28, n29, n30, n31, false_or, or_false] at transient
      exact transient
    unfold t afterJump q afterRegister GPR.set stage
    rw [read_put_other _ _ _ _ pc, read_put_other _ _ _ _ np, read_put_other _ _ _ _ np,
      read_put_other _ _ _ _ pc, read_put_other _ _ _ _ (show r ≠ x2.reg from stackReg), read_put_other _ _ _ _ np]
    rcases saved with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact head.restored 0 (by decide)
    · exact head.restored 4 (by decide)
    · exact head.restored 5 (by decide)
    · exact head.restored 6 (by decide)
    · exact head.restored 7 (by decide)
    · exact head.restored 8 (by decide)
    · exact head.restored 9 (by decide)
  · exact (final.1 r transient).symm

end Quic.RecvPN.RISCV64
