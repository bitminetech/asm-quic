import Proofs.QuicCvPutRISCV64Fetch
import Proofs.RISCV64WordRAM
import Proofs.QuicCvPutCopy

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.CvPut.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

private theorem storeByteEffect (s : RAMMachine) (src dst : regidx) (imm : BitVec 12) (word base physical : Address)
    (atDst : (rX_bits dst).run s = .ok base s) (atData : (rX_bits src).run s = .ok word s)
    (grant : OrdinaryByteWrite s (base + sign_extend (m := 64) imm) physical) :
    (execute_STORE imm src dst 1).run s = .ok (.Retire_Success ()) (patchRAM s physical (word.truncate 8)) := by
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (1 : Nat)) * 8 - 1).toNat 0).setWidth (1 * 8) =
      word.truncate 8 := rfl
  have write := registerByteWrite dst (off := sign_extend (m := 64) imm) (physical := physical) atDst
    grant (word.truncate 8)
  simp only [execute_STORE, run_bind, run_pure, width, atData]
  erw [low, write]
  rfl

inductive StoreAt : Nat → BitVec 12 → BitVec 5 → Prop
  | endText : StoreAt 272 120 5
  | zero : StoreAt 276 121 0
  | copy : StoreAt 292 0 5

theorem stepStoreByte {l s} (h : Loaded l s) {t : RAMMachine} {i j : Nat}
    {imm : BitVec 12} {rs : BitVec 5} (site : StoreAt i imm rs) (ok : requiredSize ≤ (key l s).capacity) (within : ByteStore j)
    (frame : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (base word : Address)
    (pointer : t.regs.get? .x12 = some base)
    (source : ∀ next, (rX_bits (r rs)).run (put t .nextPC next) = .ok word (put t .nextPC next))
    (addr : base + sign_extend (m := 64) imm = address (key l s).output j) :
    Executes [writeAt l.actualEntry i (address (key l s).output j) 1] t
      (put (patchRAM (put t .nextPC (address l.actualEntry (i+4)))
        (s.physicalAt (address (key l s).output j)) (word.truncate 8)) .PC (address l.actualEntry (i+4))) := by
  let staged := put t .nextPC (address l.actualEntry (i+4))
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans frame (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have ptr : (rX_bits (r 12)).run staged = .ok base staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read staged .x12 _ (inStage t _ _ _ (by decide) pointer)]
  have atPtr : (rX_bits (r 12)).run t = .ok base t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ pointer]
  have grant := h.byteGrant staged f' ok j within
  have seen : (observe (.STORE (imm, r rs, r 12, 1))).run t =
      .ok (writeAt l.actualEntry i (address (key l s).output j) 1) t := by
    have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
    simp only [observe, run_bind, readPC, atPtr, run_pure, addr]
    first | rfl | cases site <;> rfl
  have member : i ∈ offsets := by cases site <;> decide
  have enc : inst i = .STORE (imm, r rs, r 12, 1) := by cases site <;> rfl
  have decoded := decodedSite h frame member pc
  rw [enc] at decoded
  have granted : OrdinaryByteWrite staged (base + sign_extend (m := 64) imm)
      (s.physicalAt (address (key l s).output j)) := by rwa [addr]
  have effect := storeByteEffect staged (r rs) (r 12) imm word base _ ptr
    (source (address l.actualEntry (i+4))) granted
  refine .next pc (stepFinish pc decoded seen ?_ ?_) (.stop _)
  · rw [nextAddress]
    exact effect
  · exact read_put _ _ _

private theorem branchStep {l s} (h : Loaded l s) {t : RAMMachine} {i : Nat}
    {rel : bop} {a b : BitVec 5} {delta : BitVec 13}
    (f : ProtectedFrame s.footprint s.machine t)
    (inside : i ∈ offsets) (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (encoding : inst i = .BTYPE (delta, r a, r b, rel))
    (destination : Address) (taken : Bool)
    (effect : ∀ staged, staged = put t .nextPC (address l.actualEntry (i+4)) →
      (execute_BTYPE delta (r a) (r b) rel).run staged = .ok (.Retire_Success ())
        (if taken then put staged .nextPC destination else staged)) :
    Executes [event l.actualEntry i] t
      (setPCs t (if taken then destination else address l.actualEntry (i+4))) := by
  refine .next pc ?_ (.stop _)
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  have seen : (observe (.BTYPE (delta, r a, r b, rel))).run t = .ok (event l.actualEntry i) t := by
    simp only [observe, run_bind, readPC, run_pure]
    rfl
  have decoded : fetchDecode.run t = .ok (some (.BTYPE (delta, r a, r b, rel))) t :=
    by rw [decodedSite h f inside pc, encoding]
  cases taken
  · apply stepFinish pc decoded seen
    · rw [nextAddress]
      exact effect _ rfl
    · exact read_put _ _ _
  · have atNext := read_put (put t .nextPC (address l.actualEntry (i+4))) .nextPC destination
    have exec := stepFinish pc decoded seen
      (by rw [nextAddress]; exact effect _ rfl) atNext
    simpa only [setPCs, overwriteNext] using exec

inductive BranchAt : Nat → Nat → BitVec 13 → BitVec 5 → BitVec 5 → bop → Prop
  | short : BranchAt 8 316 308 6 5 .BLTU
  | client : BranchAt 128 164 36 0 10 .BEQ
  | copy : BranchAt 304 288 (-16) 6 11 .BNE

def branchTest (test : bop) (lhs rhs : Address) : Bool :=
  match test with
  | .BEQ => lhs == rhs
  | .BNE => lhs != rhs
  | .BLTU => decide (lhs.toNat < rhs.toNat)
  | _ => false

theorem stepBranch {l s} (h : Loaded l s) {t : RAMMachine} {i dest : Nat}
    {imm : BitVec 13} {right left : BitVec 5} {test : bop}
    (site : BranchAt i dest imm right left test)
    (frame : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (lhs rhs : Address)
    (readL : ∀ next, (rX_bits (r left)).run (put t .nextPC next) = .ok lhs (put t .nextPC next))
    (readR : ∀ next, (rX_bits (r right)).run (put t .nextPC next) = .ok rhs (put t .nextPC next)) :
    Executes [event l.actualEntry i] t
      (setPCs t (if branchTest test lhs rhs then address l.actualEntry dest else address l.actualEntry (i+4))) := by
  have member : i ∈ offsets := by cases site <;> decide
  have targetMember : dest ∈ offsets := by cases site <;> decide
  have enc : inst i = .BTYPE (imm, r right, r left, test) := by cases site <;> rfl
  apply branchStep h frame member pc enc
  intro staged eq
  subst staged
  let next := address l.actualEntry (i+4)
  let staged := put t .nextPC next
  have hpc := inStage t next .PC _ (by decide) pc
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans frame (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have permit := permit_jump staged (address l.actualEntry dest) (alignedSite h dest targetMember)
    (zca_of_frame f' h.misa)
  have target : address l.actualEntry i + sign_extend (m := 64) imm = address l.actualEntry dest := by
    cases site
    · change l.actualEntry + 8#64 + 308#64 = l.actualEntry + 316#64; bv_omega
    · change l.actualEntry + 128#64 + 36#64 = l.actualEntry + 164#64; bv_omega
    · change l.actualEntry + 304#64 + (-16#64) = l.actualEntry + 288#64; bv_omega
  have less : zopz0zI_u lhs rhs = decide (lhs.toNat < rhs.toNat) := by
    simp [zopz0zI_u, Sail.BitVec.toNatInt]
  change (execute_BTYPE imm (r right) (r left) test).run staged = _
  have rl := readL next
  have rr := readR next
  change (rX_bits (r left)).run staged = .ok lhs staged at rl
  change (rX_bits (r right)).run staged = .ok rhs staged at rr
  cases site <;>
    simp only [execute_BTYPE, run_bind, run_pure, rl, rr, branchTest, less]
  all_goals
    try simp only [Bool.not_eq_true, Bool.not_eq_false, beq_iff_eq]
    split <;> first
    | rfl
    | simp_all only [run_bind, run_read staged .PC _ hpc, Bool.not_eq_true, Bool.not_eq_false,
        beq_iff_eq, if_pos, if_neg, target, permit] <;> rfl

inductive ReturnAt : Nat → Prop
  | success : ReturnAt 312
  | short : ReturnAt 320

theorem stepReturn {l s} (h : Loaded l s) {t : RAMMachine} {i : Nat}
    (site : ReturnAt i) (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry i)) :
    Executes [event l.actualEntry i] t (setPCs t (continuation l)) := by
  refine .next pc ?_ (.stop _)
  let staged := put t .nextPC (address l.actualEntry (i+4))
  have f' : ProtectedFrame s.footprint s.machine staged :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have link := ((f'.1 .x1 (by simp [ScratchRegister])).symm.trans h.link)
  have effect := run_link_return staged (continuation l) (address l.actualEntry (i+4)) link
    (read_put _ _ _) (halfword_aligned_of_toNat _ h.returnAligned) (zca_of_frame f' h.misa)
    (landing_disabled_of_frame f' h.misa h.senvcfg h.menvcfg h.user)
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  have seen : (observe (.JALR (0, r 1, r 0))).run t = .ok (event l.actualEntry i) t := by
    simp only [observe, run_bind, readPC, run_pure]
    try rfl
  have member : i ∈ offsets := by cases site <;> decide
  have encoding : inst i = .JALR (0, r 1, r 0) := by cases site <;> rfl
  have exec := ordinaryStep h f member pc encoding seen
    (after := put staged .nextPC (continuation l))
    (by rw [nextAddress]; exact effect) (read_put _ _ _)
  simpa only [staged, setPCs, overwriteNext] using exec

inductive ReadAt : Nat → BitVec 12 → BitVec 5 → BitVec 5 → Register → Nat → Bool → Prop
  | count : ReadAt 0 0 12 5 .x5 8 false
  | role : ReadAt 124 0 10 10 .x10 8 false
  | copy : ReadAt 288 0 11 5 .x5 1 true

theorem stepRead {l s} (h : Loaded l s) {t : RAMMachine} {i size : Nat}
    {imm : BitVec 12} {src dst : BitVec 5} {target : Register} {unsigned : Bool}
    (row : ReadAt i imm src dst target size unsigned)
    (ty : RegisterType target = Address)
    (fr : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (ptr : Address)
    (rx : (rX_bits (r src)).run t = .ok ptr t)
    (stagedRx : ∀ next, (rX_bits (r src)).run (put t .nextPC next) = .ok ptr (put t .nextPC next))
    (inScope : ReadScope (key l s) (ptr + sign_extend (m := 64) imm) size)
    (aligned : (ptr + sign_extend (m := 64) imm).toNat % size = 0) :
    Executes [readAt l.actualEntry i (ptr + sign_extend (m := 64) imm) size] t
      (advance t target
        (ty.symm ▸ (mappedBytes (view s t) (ptr + sign_extend (m := 64) imm) size).setWidth 64)
        (address l.actualEntry (i+4))) := by
  let staged := put t .nextPC (address l.actualEntry (i+4))
  let a := ptr + sign_extend (m := 64) imm
  have held : ProtectedFrame s.footprint s.machine staged :=
    frame_trans fr (frame_put _ _ _ _ (by simp [ScratchRegister]))
  obtain ⟨grant, transform⟩ := h.readGrant staged held a size inScope
  obtain ⟨⟨ms, status, mp⟩, user, mode, hm⟩ := stagesRead h held
  have source : (rX_bits (r src)).run staged = .ok ptr staged := stagedRx _
  have member : i ∈ offsets := by cases row <;> decide
  have enc : inst i = .LOAD (imm, r src, r dst, unsigned, size) := by cases row <;> rfl
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  have seen : (observe (.LOAD (imm, r src, r dst, unsigned, size))).run t =
      .ok (readAt l.actualEntry i a size) t := by
    simp only [observe, run_bind, readPC, rx, run_pure, readAt, event, a, Int.toNat_natCast]
  have decoded := decodedSite h fr member pc
  rw [enc] at decoded
  refine .next pc (stepFinish pc decoded seen ?_ ?_) (.stop _)
  · rw [nextAddress]
    change (execute_LOAD imm (r src) (r dst) unsigned size).run staged = _
    have width : ((PreSail.assert (size ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := by
      cases row <;> rfl
    simp only [execute_LOAD, run_bind, width]
    cases row with
    | count | role =>
      have rd := registerWordRead _ source transform ms mode status mp user hm grant aligned
      have rd' : (vmem_read _ (sign_extend (m := 64) _) 8 (.Load .Data) false false false).run staged =
          .ok (.Ok (mappedBytes (view s t) a 8)) staged := rd
      erw [rd']
      simp [extend_value, sign_extend, Sail.BitVec.signExtend, a]
      rfl
    | copy =>
      have rd := registerWidth1Read _ source transform ms mode status mp user hm grant aligned
      have rd' : (vmem_read _ (sign_extend (m := 64) _) 1 (.Load .Data) false false false).run staged =
          .ok (.Ok (mappedBytes (view s t) a 1)) staged := rd
      erw [rd']
      rfl
  · exact (read_put_other _ _ _ _ (by cases row <;> decide)).trans (read_put _ _ _)

end Quic.CvPut.RISCV64
