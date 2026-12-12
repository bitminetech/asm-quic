import Proofs.QuicRxLimitsRISCV64Registers

set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

noncomputable section
namespace Quic.RxLimits.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

def event (base : Address) (i width : Nat) : Access :=
  ⟨address base i, fetchWidth (address base i) width, none, none⟩

theorem observe_pure {s : RAMMachine} {base : Address} {i width : Nat}
    (ins : instruction) (atPC : s.regs.get? .PC = some (address base i))
    (simple : ∀ (w : Nat), observed w ins = do
      let pc ← get_arch_pc ()
      return ⟨pc, w, none, none⟩) :
    (observed (fetchWidth (address base i) width) ins).run s = .ok (event base i width) s := by
  rw [simple]
  have h : (get_arch_pc ()).run s = .ok (address base i) s := run_read _ _ _ atPC
  simp only [run_bind, h, run_pure, event]

private theorem stepValue {l s} (h : Loaded l s) {t : RAMMachine}
    {i width : Nat} {ins : instruction} (reg : Gpr) (v : Word)
    (frame : ProtectedFrame s.footprint s.machine t) (member : i ∈ sites)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (enc : expandedAt i = some (width, ins))
    (obs : (observed (fetchWidth (address l.actualEntry i) width) ins).run t =
      .ok (event l.actualEntry i width) t)
    (effect : (scalar ins).run (put t .nextPC (address l.actualEntry (i+width))) =
      .ok (.Retire_Success ()) (reg.set (put t .nextPC (address l.actualEntry (i+width))) v)) :
    Executes [event l.actualEntry i width] t (update t reg v (address l.actualEntry (i+width))) := by
  refine .next pc (ordinaryStep h frame member pc enc obs ?_ ?_) (.stop _)
  · rwa [nextAddress]
  · cases reg <;> exact (read_put_other _ _ .nextPC _ (by decide)).trans (read_put _ _ _)

theorem stepAdd {l s} (h : Loaded l s) {t : RAMMachine} {i width : Nat}
    (dest : Gpr) (src : Option Gpr) (imm : BitVec 12)
    (frame : ProtectedFrame s.footprint s.machine t) (member : i ∈ sites)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (enc : expandedAt i = some (width, .ITYPE (imm, r (sourceIndex src), r dest.idx, .ADDI)))
    (v : Word) (haveSrc : getSource t src = some v) :
    Executes [event l.actualEntry i width] t
      (update t dest (v + sign_extend (m := 64) imm) (address l.actualEntry (i+width))) := by
  let staged := put t .nextPC (address l.actualEntry (i+width))
  have get := readSource staged src v ((getSource_next ..).trans haveSrc)
  refine stepValue h dest _ frame member pc enc (observe_pure _ pc (fun _ => rfl)) ?_
  change (execute_ITYPE imm (r (sourceIndex src)) (r dest.idx) .ADDI).run staged = _
  simp only [execute_ITYPE, run_bind, run_pure, get, dest.write]
  rfl

def logicalShift (v : Word) (imm : BitVec 6) : Word :=
  Sail.shift_bits_right v (Sail.BitVec.extractLsb imm (Int.ofNat Functions.log2_xlen - 1).toNat 0)

theorem stepShift {l s} (h : Loaded l s) {t : RAMMachine} {i width : Nat}
    (dest src : Gpr) (imm : BitVec 6)
    (frame : ProtectedFrame s.footprint s.machine t) (member : i ∈ sites)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (enc : expandedAt i = some (width, .SHIFTIOP (imm, r src.idx, r dest.idx, .SRLI)))
    (v : Word) (haveSrc : src.get t = some v) :
    Executes [event l.actualEntry i width] t
      (update t dest (logicalShift v imm) (address l.actualEntry (i+width))) := by
  let staged := put t .nextPC (address l.actualEntry (i+width))
  have get := src.read staged v ((src.get_next ..).trans haveSrc)
  refine stepValue h dest _ frame member pc enc (observe_pure _ pc (fun _ => rfl)) ?_
  change (execute_SHIFTIOP imm (r src.idx) (r dest.idx) .SRLI).run staged = _
  simp only [execute_SHIFTIOP, run_bind, run_pure, get, dest.write, logicalShift]
  rfl

inductive Arithmetic where
  | add | sub

def Arithmetic.op : Arithmetic → rop
  | .add => .ADD
  | .sub => .SUB

def Arithmetic.apply : Arithmetic → Word → Word → Word
  | .add => (· + ·)
  | .sub => (· - ·)

theorem stepArith {l s} (h : Loaded l s) {t : RAMMachine} {i width : Nat}
    (dest lhs rhs : Gpr) (kind : Arithmetic)
    (frame : ProtectedFrame s.footprint s.machine t) (member : i ∈ sites)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (enc : expandedAt i = some (width, .RTYPE (r rhs.idx, r lhs.idx, r dest.idx, kind.op)))
    (a b : Word) (ha : lhs.get t = some a) (hb : rhs.get t = some b) :
    Executes [event l.actualEntry i width] t
      (update t dest (kind.apply a b) (address l.actualEntry (i+width))) := by
  let staged := put t .nextPC (address l.actualEntry (i+width))
  have left := lhs.read staged a ((lhs.get_next ..).trans ha)
  have right := rhs.read staged b ((rhs.get_next ..).trans hb)
  refine stepValue h dest _ frame member pc enc (observe_pure _ pc (fun _ => rfl)) ?_
  change (execute_RTYPE (r rhs.idx) (r lhs.idx) (r dest.idx) kind.op).run staged = _
  cases kind <;> simp only [Arithmetic.op, Arithmetic.apply, execute_RTYPE, run_bind,
    run_pure, left, right, dest.write] <;> rfl

def condition (rel : bop) (src1 src2 : Address) : Bool :=
  match rel with
  | .BEQ => src1 == src2
  | .BNE => src1 != src2
  | .BLT => zopz0zI_s src1 src2
  | .BGE => zopz0zKzJ_s src1 src2
  | .BLTU => zopz0zI_u src1 src2
  | .BGEU => zopz0zKzJ_u src1 src2

theorem stepBranch {l s} (h : Loaded l s) {t : RAMMachine} {i width target : Nat}
    (rel : bop) (lhs rhs : Option Gpr) (delta : BitVec 13)
    (f : ProtectedFrame s.footprint s.machine t)
    (inside : i ∈ sites) (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (encoding : expandedAt i = some (width, .BTYPE (delta, r (sourceIndex rhs), r (sourceIndex lhs), rel)))
    (targetSite : target ∈ sites)
    (destination : address l.actualEntry i + sign_extend (m := 64) delta = address l.actualEntry target)
    (a b : Word) (ha : getSource t lhs = some a) (hb : getSource t rhs = some b) :
    Executes [event l.actualEntry i width] t
      (setPCs t (if condition rel a b then address l.actualEntry target else address l.actualEntry (i+width))) := by
  let staged := put t .nextPC (address l.actualEntry (i+width))
  have readPC := inStage t (address l.actualEntry (i+width)) .PC _ (by decide) pc
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have permitted := permit_jump staged (address l.actualEntry target) (alignedSite h target targetSite)
    (zca_of_frame f' h.misa)
  have left := readSource staged lhs a ((getSource_next ..).trans ha)
  have right := readSource staged rhs b ((getSource_next ..).trans hb)
  have execute : (execute_BTYPE delta (r (sourceIndex rhs)) (r (sourceIndex lhs)) rel).run staged =
      .ok (.Retire_Success ())
        (if condition rel a b then put staged .nextPC (address l.actualEntry target) else staged) := by
    cases rel <;>
      simp only [condition, execute_BTYPE, run_bind, left, right, run_pure] <;>
      split <;> first
        | simp only [run_bind, run_read staged .PC _ readPC]; rw [destination]; exact permitted
        | rfl
  have seen := observe_pure (i := i) (width := width)
    (.BTYPE (delta, r (sourceIndex rhs), r (sourceIndex lhs), rel)) pc (fun _ => rfl)
  refine .next pc ?_ (.stop _)
  cases taken : condition rel a b
  · simp only [taken, Bool.false_eq_true, if_false] at execute ⊢
    apply ordinaryStep h f inside pc encoding seen (after := staged)
    · rwa [nextAddress]
    · exact read_put _ _ _
  · simp only [taken, if_pos rfl] at execute ⊢
    have step := ordinaryStep h f inside pc encoding seen (by rw [nextAddress]; exact execute)
      (read_put staged .nextPC (address l.actualEntry target))
    simpa only [staged, setPCs, overwriteNext] using step

private theorem jumpEffect (s : RAMMachine) (pc next : Address) (offset : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) offset) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL offset (.Regidx 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC (pc + sign_extend (m := 64) offset)) := by
  have zeroWrite (m : RAMMachine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC,
    permit_jump s _ aligned compressed, zeroWrite]

theorem stepJump {l s} (h : Loaded l s) {t : RAMMachine} {i width target : Nat}
    (offset : BitVec 21) (f : ProtectedFrame s.footprint s.machine t)
    (member : i ∈ sites) (targetSite : target ∈ sites)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (encoding : expandedAt i = some (width, .JAL (offset, r 0)))
    (destination : address l.actualEntry i + sign_extend (m := 64) offset = address l.actualEntry target) :
    Executes [event l.actualEntry i width] t (setPCs t (address l.actualEntry target)) := by
  let staged := put t .nextPC (address l.actualEntry (i+width))
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have aligned : Sail.BitVec.access (address l.actualEntry i + sign_extend (m := 64) offset) 0 = 0#1 := by
    rw [destination]
    exact alignedSite h target targetSite
  have effect := jumpEffect staged (address l.actualEntry i) (address l.actualEntry (i+width)) offset
    (inStage t _ .PC _ (by decide) pc) (read_put _ _ _) aligned (zca_of_frame f' h.misa)
  rw [destination] at effect
  refine .next pc ?_ (.stop _)
  have run := ordinaryStep h f member pc encoding (observe_pure _ pc (fun _ => rfl))
    (by rw [nextAddress]; exact effect) (read_put _ _ _)
  simpa only [staged, setPCs, overwriteNext] using run

theorem stepReturn {l s} (h : Loaded l s) {t : RAMMachine} {i width : Nat}
    (f : ProtectedFrame s.footprint s.machine t) (member : i ∈ sites)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (encoding : expandedAt i = some (width, .JALR (0, r 1, r 0))) :
    Executes [event l.actualEntry i width] t (setPCs t (returnPC l)) := by
  let staged := put t .nextPC (address l.actualEntry (i+width))
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have link := ((f'.1 .x1 (by simp [ScratchRegister])).symm.trans h.atLink)
  have effect := run_link_return staged (returnPC l) (address l.actualEntry (i+width)) link
    (read_put _ _ _) (halfword_aligned_of_toNat _ h.returnAligned) (zca_of_frame f' h.misa)
    (landing_disabled_of_frame f' h.misa h.supervisor h.machineConfig h.mode)
  refine .next pc ?_ (.stop _)
  have run := ordinaryStep h f member pc encoding (observe_pure _ pc (fun _ => rfl))
    (by rw [nextAddress]; exact effect) (read_put _ _ _)
  simpa only [staged, setPCs, overwriteNext] using run

end Quic.RxLimits.RISCV64
