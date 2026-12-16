import Proofs.RISCV64ResidentWord
import Proofs.QuicDerSigPutRISCV64Execution

set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

noncomputable section

namespace Quic.DerSigPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.DerIntPut (Access address event readAt writeAt)
open Quic.DerIntPut.RISCV64 (Guest r reg view scalar observed advance setPCs inStage)

theorem CallFrame.scratch {s : Guest} {t : RAMMachine} (h : CallFrame s t)
    (q : Register) (val : RegisterType q) (hs : ScratchRegister q)
    (x1 : (t.regs.get? .x1).isSome) (x2 : (t.regs.get? .x2).isSome) :
    CallFrame s (put t q val) := by
  have k := controls_put_scratch t q val hs
  exact h.transport (fun r hr _ _ => k r hr) (fun _ _ => rfl) (.refl t)
    (by rwa [← k .x1 (by simp [ScratchRegister])])
    (by rwa [← k .x2 (by simp [ScratchRegister])])

theorem CallFrame.bookkeeping {s : Guest} {t : RAMMachine} (h : CallFrame s t)
    (q : Register) (val : RegisterType q) (hs : q = .x1 ∨ q = .x2)
    (x1 : (t.regs.get? .x1).isSome) (x2 : (t.regs.get? .x2).isSome) :
    CallFrame s (put t q val) := by
  refine h.transport (fun r _ a b => (read_put_other _ _ _ _ (hs.elim
    (fun h => h ▸ a) (fun h => h ▸ b))).symm) (fun _ _ => rfl) (.refl t) ?_ ?_
  · rcases hs with rfl | rfl
    · rw [read_put]; rfl
    · rwa [read_put_other _ _ _ _ (by decide : Register.x1 ≠ .x2)]
  · rcases hs with rfl | rfl
    · rwa [read_put_other _ _ _ _ (by decide : Register.x2 ≠ .x1)]
    · rw [read_put]; rfl

theorem unobserved {s : RAMMachine} {b : Address} {i : Nat} {ins : instruction}
    (pc : s.regs.get? .PC = some (address b i))
    (plain : match ins with | .LOAD _ | .STORE _ => False | _ => True) :
    (observed ins).run s = .ok (event b i) s := by
  have archPC : (get_arch_pc ()).run s = .ok (address b i) s := run_read _ .PC _ pc
  cases ins <;> first | exact plain.elim | simp only [observed, run_bind, run_pure, archPC, event]

theorem stepAdd {l s t i width imm src dst} {q : Register} (h : Loaded l s)
    (f : CallFrame s t) (site : i ∈ offsetsRISCV64)
    (encoding : expandedAt i = some (width, .ITYPE (imm, r src, r dst, .ADDI)))
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (value : Address) (dstTy : RegisterType q = Address) (notPC : q ≠ .nextPC)
    (get : ∀ next, (rX_bits (r src)).run (put t .nextPC next) = .ok value (put t .nextPC next))
    (set : ∀ m v, (wX_bits (r dst) v).run m = .ok () (put m q (dstTy.symm ▸ v))) :
    Executes [event l.actualEntry i] t
      (advance t q (dstTy.symm ▸ (value + sign_extend (m := 64) imm)) (address l.actualEntry (i+width))) := by
  refine .next pc ?_ (.stop _)
  unfold advance
  refine ordinaryStep h f site pc encoding (unobserved pc trivial) ?_ ?_
  · simp only [scalar, execute_ITYPE, run_bind, run_pure, get, set]
    rfl
  · exact (read_put_other _ _ _ _ (Ne.symm notPC)).trans (read_put _ _ _)

theorem stepAddRegister {l s t i width rhs lhs dst} {q : Register} (h : Loaded l s)
    (f : CallFrame s t) (site : i ∈ offsetsRISCV64)
    (encoding : expandedAt i = some (width, .RTYPE (r rhs, r lhs, r dst, .ADD)))
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (x y : Address) (dstTy : RegisterType q = Address) (notPC : q ≠ .nextPC)
    (getX : ∀ next, (rX_bits (r lhs)).run (put t .nextPC next) = .ok x (put t .nextPC next))
    (getY : ∀ next, (rX_bits (r rhs)).run (put t .nextPC next) = .ok y (put t .nextPC next))
    (set : ∀ m v, (wX_bits (r dst) v).run m = .ok () (put m q (dstTy.symm ▸ v))) :
    Executes [event l.actualEntry i] t
      (advance t q (dstTy.symm ▸ (x+y)) (address l.actualEntry (i+width))) := by
  refine .next pc ?_ (.stop _)
  unfold advance
  refine ordinaryStep h f site pc encoding (unobserved pc trivial) ?_ ?_
  · simp only [scalar, execute_RTYPE, run_bind, run_pure, getX, getY, set]
    rfl
  · exact (read_put_other _ _ _ _ (Ne.symm notPC)).trans (read_put _ _ _)

theorem overwriteNext (s : RAMMachine) (old a : Address) :
    put (put s .nextPC old) .nextPC a = put s .nextPC a := by
  simp [put]
  apply Std.ExtDHashMap.ext_get?
  intro reg
  by_cases h : Register.nextPC = reg <;> simp [h, Std.ExtDHashMap.get?_insert]

theorem callEffect (s : RAMMachine) (pc next : Address) (offset : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) offset) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL offset (r 1)).run s =
      .ok (.Retire_Success ()) (put (put s .nextPC (pc + sign_extend (m := 64) offset)) .x1 next) := by
  have link (m : RAMMachine) : (wX_bits (r 1) next).run m = .ok () (put m .x1 next) := rfl
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC,
    permit_jump s _ aligned compressed, link]

theorem stepCall {l s t i offset} (h : Loaded l s) (f : CallFrame s t)
    (site : i ∈ offsetsRISCV64) (enc : expandedAt i = some (4, .JAL (offset, r 1)))
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (target : address l.actualEntry i + sign_extend (m := 64) offset = nestedEntry l)
    (aligned : Sail.BitVec.access (nestedEntry l) 0 = 0#1) :
    Executes [event l.actualEntry i] t
      (put (put (put t .nextPC (nestedEntry l)) .x1 (address l.actualEntry (i+4))) .PC (nestedEntry l)) := by
  let staged := put t .nextPC (address l.actualEntry (i+4))
  have mi := trackedReg f (q := .misa) (by simp [ScratchRegister]) (by decide) (by decide) h.misa
  have effect := callEffect staged (address l.actualEntry i) (address l.actualEntry (i+4)) offset
    (inStage _ _ _ _ (by decide) pc) (read_put _ _ _) (target.symm ▸ aligned)
    (zca_after_nextPC _ _ mi)
  rw [target] at effect
  have step := ordinaryStep h f site pc enc (unobserved pc trivial) effect
    ((read_put_other _ .x1 .nextPC _ (by decide)).trans (read_put _ _ _))
  exact .next pc (by simpa only [staged, overwriteNext] using step) (.stop _)

theorem stepReturn {l s t} (h : Loaded l s) (f : CallFrame s t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 70))
    (link : t.regs.get? .x1 = some (Quic.DerIntPut.callReturn l)) :
    Executes [event l.actualEntry 70] t (setPCs t (Quic.DerIntPut.callReturn l)) := by
  let next := address l.actualEntry 72
  let staged := put t .nextPC next
  have mi := trackedReg f (q := .misa) (by simp [ScratchRegister]) (by decide) (by decide) h.misa
  have su := trackedReg f (q := .senvcfg) (by simp [ScratchRegister]) (by decide) (by decide) h.supervisor
  have ma := trackedReg f (q := .menvcfg) (by simp [ScratchRegister]) (by decide) (by decide) h.machineConfig
  have pr := trackedReg f (q := .cur_privilege) (by simp [ScratchRegister]) (by decide) (by decide) h.mode
  have e := run_link_return staged (Quic.DerIntPut.callReturn l) next (inStage _ _ _ _ (by decide) link)
    (read_put _ _ _) (halfword_aligned_of_toNat _ h.returnAligned) (zca_after_nextPC _ _ mi)
    (landing_pads_after_nextPC _ _ mi su ma pr)
  have exec := ordinaryStep h f (by decide : 70 ∈ offsetsRISCV64) pc (width := 2) rfl
    (unobserved pc trivial) (after := put staged .nextPC (Quic.DerIntPut.callReturn l)) e (read_put _ _ _)
  exact .next pc (by simpa only [staged, next, setPCs, overwriteNext] using exec) (.stop _)

end Quic.DerSigPut.RISCV64
