import Proofs.QuicDerSigGetRISCV64Capacity

set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

noncomputable section
namespace Quic.DerSigGet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.DerIntGet (Access address address_zero region callReturn)
open Quic.DerIntGet.RISCV64 (r reg Assignment GPR Resolved advance setPCs branchTest)

theorem liveWord_mem {g s t a} (eq : t.mem = s.mem) : liveWord g t a = liveWord g s a := by
  unfold liveWord view liveByte
  rw [eq]

theorem ByteFrame.memRight {g w s t u} (h : ByteFrame g w s t) (eq : u.mem = t.mem) : ByteFrame g w s u :=
  fun a outside => (show liveByte g u a = liveByte g t a by unfold liveByte; rw [eq]).trans (h a outside)

theorem ByteFrame.memLeft {g w s t u} (h : ByteFrame g w s t) (eq : u.mem = s.mem) : ByteFrame g w u t :=
  fun a outside => (h a outside).trans (show liveByte g s a = liveByte g u a by unfold liveByte; rw [eq])

theorem Stage.jump' {l g s i f link dest imm} (a : Stage l g s i f link) (h : Loaded l g)
    (site : i ∈ offsetsRISCV64) (target : dest ∈ offsetsRISCV64)
    (enc : expandedAt i = some (4, .JAL (imm, r 0)))
    (ea : address l.actualEntry i + sign_extend (m := 64) imm = address l.actualEntry dest) :
    ∃ t, Executes [event l.actualEntry i] s t ∧ Stage l g t dest f link ∧ t.mem = s.mem :=
  ⟨_, stepJump h a.frame.frame site target a.pc enc ea, a.setPCs _, rfl⟩

theorem restoreLink {l g s f link} (a : Stage l g s 208 f link) (h : Loaded l g)
    (sp : f .x2 = frameAddress (key l g)) (saved : savedWord (key l g) g s 8 = callReturn l) :
    ∃ t, Executes [readAt l.actualEntry 208 (stackSlot (key l g) 8) 8] s t ∧
      Stage l g t 212 f (callReturn l) ∧ t.mem = s.mem := by
  let p := key l g
  let ptr := stackSlot p 8
  let t := advance s .x1 (callReturn l) (address l.actualEntry 212)
  have ea : f .x2 + sign_extend (m := 64) (64#12) = ptr := by rw [sp]; rfl
  have run := stepLoadWord h a.frame.frame (by decide : 208 ∈ offsetsRISCV64) (q := .x1)
    (dst := 1) (src := 2) (width := 4) rfl a.pc (f .x2) ptr ea
    (a.regs.at .x2) (fun next => (a.regs.stage next).at .x2) rfl (by decide) (fun _ _ => rfl)
    (fun _ fr => h.stackRead _ fr 8 (by decide)) (stackWordAligned h 8) a.frame.x1 a.frame.x2
  change liveWord g s ptr = callReturn l at saved
  change Executes _ s (advance s .x1 (liveWord g s ptr) (address l.actualEntry 212)) at run
  rw [saved] at run
  have regs : Resolved t f :=
    (((a.regs.stage (address l.actualEntry 212)).pc .x1 (callReturn l) (by intro r; cases r <;> decide)).pc
      .PC (address l.actualEntry 212) (by intro r; cases r <;> decide))
  exact ⟨t, run, ⟨read_put _ _ _, regs, a.frame.advance _ _ _ (by simp),
    (read_put_other _ .PC .x1 _ (by decide)).trans (read_put _ _ _)⟩, rfl⟩

def returnTrace (p : Public) : List Access :=
  [readAt p.entry 208 (stackSlot p 8) 8, event p.entry 212, event p.entry 216]

theorem finishReturn {l g s f link} (a : Stage l g s 208 f link) (h : Loaded l g)
    (sp : f .x2 = frameAddress (key l g)) (saved : savedWord (key l g) g s 8 = callReturn l) :
    ∃ t, Executes (returnTrace (key l g)) s t ∧ t.regs.get? .PC = some (callReturn l) ∧
      t.regs.get? .nextPC = some (callReturn l) ∧ reg t .x10 = f .x10 ∧ t.mem = s.mem ∧
      Frame g {g with machine := t} := by
  let p := key l g
  obtain ⟨u, load, a212, memU⟩ := restoreLink a h sp saved
  obtain ⟨v, free, a216, memV⟩ := a212.add' h .x2 (some .x2) 80 p.sp (by decide) rfl
    (by change f .x2 + 80#64 = p.sp; rw [sp]; change p.sp - 80#64 + 80#64 = p.sp; bv_omega)
  let t := setPCs v (callReturn l)
  have run := stepReturn h a216.frame.frame a216.pc a216.lr
  have active : Active g t :=
    (a216.frame.update .nextPC (callReturn l) (by simp [ScratchRegister])).update
      .PC (callReturn l) (by simp [ScratchRegister])
  have r1 : t.regs.get? .x1 = g.machine.regs.get? .x1 :=
    (read_put_other _ .PC .x1 _ (by decide)).trans
      ((read_put_other _ .nextPC .x1 _ (by decide)).trans (a216.lr.trans h.link.symm))
  have r2 : t.regs.get? .x2 = g.machine.regs.get? .x2 := by
    rw [show t.regs.get? .x2 = v.regs.get? .x2 from (read_put_other _ .PC .x2 _ (by decide)).trans
      (read_put_other _ .nextPC .x2 _ (by decide))]
    have rsp : v.regs.get? .x2 = some p.sp := a216.regs .x2
    obtain ⟨w, atSp⟩ := Option.isSome_iff_exists.mp (h.registers .x2 (by decide))
    have shape : p.sp = w := by simp [p, key, reg, atSp]
    rw [rsp, shape, atSp]
  have status : reg t .x10 = f .x10 := by
    have read : t.regs.get? .x10 = some (f .x10) := (a216.regs.setPCs _) .x10
    rw [reg, read]
    rfl
  exact ⟨t, load.append (free.append run), read_put _ _ _,
    (read_put_other _ .PC .nextPC _ (by decide)).trans (read_put _ _ _),
    status, memV.trans memU, ⟨active.frame.protected r1 r2, active.aux, rfl⟩⟩

def sizingTrace (p : Public) : List Access :=
  capacityTrace p ++ [event p.entry 184, event p.entry 188] ++ returnTrace p

theorem sizingTail {l g s f link} (a : Stage l g s 184 f link) (h : Loaded l g)
    (sp : f .x2 = frameAddress (key l g)) (saved : savedWord (key l g) g s 8 = callReturn l) :
    ∃ t, Executes ([event l.actualEntry 184, event l.actualEntry 188] ++ returnTrace (key l g)) s t ∧
      t.regs.get? .PC = some (callReturn l) ∧ t.regs.get? .nextPC = some (callReturn l) ∧
      reg t .x10 = 1 ∧ t.mem = s.mem ∧ Frame g {g with machine := t} := by
  obtain ⟨u, mark, a188, memU⟩ := a.add' h .x10 none 1 1 (by decide) rfl rfl
  obtain ⟨v, jump, a208, memV⟩ := a188.jump' h (dest := 208) (by decide) (by decide) rfl
    (by change l.actualEntry + 188#64 + 20#64 = l.actualEntry + 208#64; bv_omega)
  have atSlot : savedWord (key l g) g v 8 = callReturn l :=
    (liveWord_mem (memV.trans memU)).trans saved
  obtain ⟨t, run, pc, next, status, same, frame⟩ := finishReturn a208 h sp atSlot
  exact ⟨t, (mark.append jump).append run, pc, next, status, same.trans (memV.trans memU), frame⟩

end Quic.DerSigGet.RISCV64
