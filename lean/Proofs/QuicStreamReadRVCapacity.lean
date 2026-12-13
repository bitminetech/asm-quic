import Proofs.QuicStreamReadRVPaths

noncomputable section
namespace Quic.StreamRead.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def capacityStart (l : Load .linuxRV) (s : Guest) : Word := read64 s (address (key l s).extents 16)
def capacityExtent (l : Load .linuxRV) (s : Guest) : Word := read64 s (address (key l s).extents 8)
def capacityCount (l : Load .linuxRV) (s : Guest) : Word := read64 s (address (key l s).request 8)

def capacityTrace (l : Load .linuxRV) (s : Guest) : List Access :=
  let k := key l s
  let start := capacityStart l s
  let extent := capacityExtent l s
  let count := capacityCount l s
  [readAt k.entry 0 2 (address k.extents 16), readAt k.entry 2 4 (address k.extents 8), plain k.entry 6 4] ++
  if extent < start then [] else
  [plain k.entry 10 4, readAt k.entry 14 4 (address k.request 8), plain k.entry 18 4] ++
  if extent - start < count then [] else [plain k.entry 22 4]

instance (r : Request) : Decidable (destinationFits r) := by
  unfold destinationFits
  infer_instance

theorem capacityFit (l : Load .linuxRV) (s : Guest) :
    destinationFits (key l s).values ↔ capacityStart l s ≤ capacityExtent l s ∧
      capacityCount l s ≤ capacityExtent l s - capacityStart l s := by
  change (capacityStart l s).toNat + (capacityCount l s).toNat ≤ (capacityExtent l s).toNat ↔ _
  constructor
  · intro h
    have order : capacityStart l s ≤ capacityExtent l s := by
      change (capacityStart l s).toNat ≤ (capacityExtent l s).toNat
      omega
    refine ⟨order, ?_⟩
    change (capacityCount l s).toNat ≤ (capacityExtent l s - capacityStart l s).toNat
    rw [BitVec.toNat_sub_of_le order]
    omega
  · rintro ⟨order, enough⟩
    change (capacityCount l s).toNat ≤ (capacityExtent l s - capacityStart l s).toNat at enough
    rw [BitVec.toNat_sub_of_le order] at enough
    change (capacityStart l s).toNat ≤ (capacityExtent l s).toNat at order
    omega

structure CapacityResult (l : Load .linuxRV) (s : Guest) (t : RAMMachine) : Prop where
  info : Stable s t
  mem : t.mem = s.machine.mem
  pc : At l.actualEntry t (if ¬ destinationFits (key l s).values then 184
    else if (key l s).values.count = 0 then 188 else 26)
  kept : ∀ r, r ≠ .nextPC → r ≠ .PC → r ≠ .x5 → r ≠ .x15 → r ≠ .x16 →
    t.regs.get? r = s.machine.regs.get? r
  start : destinationFits (key l s).values → t.regs.get? .x15 = some (capacityStart l s)
  count : destinationFits (key l s).values → t.regs.get? .x16 = some (capacityCount l s)

theorem capacityWalk {l : Load .linuxRV} {s : Guest} (h : Loaded l s) :
    ∃ t, Executes l.actualEntry (capacityTrace l s) s.machine t ∧ CapacityResult l s t := by
  let k := key l s
  let b := l.actualEntry
  let start := capacityStart l s
  let extent := capacityExtent l s
  let count := capacityCount l s
  have badStartEq : (capacityExtent l s < capacityStart l s) = (extent < start) := rfl
  have badCountEq : (capacityExtent l s - capacityStart l s < capacityCount l s) = (extent-start < count) := rfl
  let p := s.machine
  have info := Stable.initial s
  have ptr13 : p.regs.get? .x13 = some k.extents := reg_known (h.registers _ (by simp))
  have ptr12 : p.regs.get? .x12 = some k.request := reg_known (h.registers _ (by simp))
  have extentLoan : extentsRegion k ∈ dataLoans .linuxRV k := by simp [dataLoans]
  have requestLoan : requestRegion k ∈ dataLoans .linuxRV k := by simp [dataLoans]
  have extAlign : k.extents.toNat % 8 = 0 := h.geometry.aligned _ (by simp [k])
  have reqAlign : k.request.toNat % 8 = 0 := h.geometry.aligned _ (by simp [k])
  have scope0 : ReadScope k (address k.extents 16) 8 :=
    scopeWord h.geometry extentLoan extAlign (by decide) (by change 16+8 ≤ 24; decide)
  have scope2 : ReadScope k (address k.extents 8) 8 :=
    scopeWord h.geometry extentLoan extAlign (by decide) (by change 8+8 ≤ 24; decide)
  have scope14 : ReadScope k (address k.request 8) 8 :=
    scopeWord h.geometry requestLoan reqAlign (by decide) (by change 8+8 ≤ 16; decide)
  let m2 := advance b p 0 2 .x15 start
  have f2 : Stable s m2 := info.advance b 0 2 .x15 start (by simp [ScratchRegister])
  have initPC : At b p 0 := by
    change p.regs.get? .PC = some (address b 0)
    rw [address_zero]
    exact h.pc
  have w0 : Executes b [readAt b 0 2 (address k.extents 16)] p m2 :=
    site0 (loc := address k.extents 16) h info.framed initPC ptr13 rfl scope0 (scope0.1.resolve_right (by decide)).2
  let m6 := advance b m2 2 4 .x5 extent
  have f6 : Stable s m6 := f2.advance b 2 4 .x5 extent (by simp [ScratchRegister])
  have ptr2 : m2.regs.get? .x13 = some k.extents := (advanceKeep _ (by decide) (by decide) (by decide)).trans ptr13
  have w2 : Executes b [readAt b 2 4 (address k.extents 8)] m2 m6 := by
    have w := site2 (loc := address k.extents 8) h f2.framed (advancePC b p 0 2 .x15 start) ptr2 rfl scope2
      (scope2.1.resolve_right (by decide)).2
    rw [mappedWordStable h f2.framed scope2] at w
    exact w
  have rstart6 : m6.regs.get? .x15 = some start :=
    (advanceKeep _ (by decide) (by decide) (by decide)).trans (advanceRead _ (by decide))
  have rextent6 : m6.regs.get? .x5 = some extent := advanceRead _ (by decide)
  have w6 := site6 h f6.framed (advancePC b m2 2 4 .x5 extent) rextent6 rstart6
  have begin := append w0 (append w2 w6)
  have branch6 : branchCond extent start .BLTU = decide (extent < start) := rfl
  simp only [branch6, decide_eq_true_eq] at begin
  by_cases badStart : extent < start
  · have fail : ¬ destinationFits k.values :=
      fun good => BitVec.not_le.mpr badStart ((capacityFit l s).mp good).1
    refine ⟨jump b m6 184, ?_, f6.jump b 184, rfl, ?_, ?_,
      fun good => (fail good).elim, fun good => (fail good).elim⟩
    · simp only [if_pos badStart] at begin
      simpa only [capacityTrace, badStartEq, badCountEq, if_pos badStart, List.append_nil] using begin
    · rw [if_pos fail]
      exact jumpPC _ _ _
    · intro r next pc x5 x15 _
      exact (branchKeep pc next).trans ((advanceKeep _ pc next x5).trans (advanceKeep _ pc next x15))
  simp only [if_neg badStart] at begin
  let m10 := jump b m6 10
  let m14 := advance b m10 10 4 .x5 (extent-start)
  have f10 : Stable s m10 := f6.jump b 10
  have f14 : Stable s m14 := f10.advance b 10 4 .x5 (extent-start) (by simp [ScratchRegister])
  have w10 := site10 h f10.framed (jumpPC b m6 10)
    ((branchKeep (by decide) (by decide)).trans rextent6) ((branchKeep (by decide) (by decide)).trans rstart6)
  have rptr14 : m14.regs.get? .x12 = some k.request :=
    (advanceKeep _ (by decide) (by decide) (by decide)).trans
      ((branchKeep (by decide) (by decide)).trans
        ((advanceKeep _ (by decide) (by decide) (by decide)).trans
          ((advanceKeep _ (by decide) (by decide) (by decide)).trans ptr12)))
  let m18 := advance b m14 14 4 .x16 count
  have f18 : Stable s m18 := f14.advance b 14 4 .x16 count (by simp [ScratchRegister])
  have w14 : Executes b [readAt b 14 4 (address k.request 8)] m14 m18 := by
    have w := site14 (loc := address k.request 8) h f14.framed (advancePC b m10 10 4 .x5 (extent-start)) rptr14 rfl scope14
      (scope14.1.resolve_right (by decide)).2
    rw [mappedWordStable h f14.framed scope14] at w
    exact w
  have w18 := site18 h f18.framed (advancePC b m14 14 4 .x16 count)
    ((advanceKeep _ (by decide) (by decide) (by decide)).trans (advanceRead _ (by decide)))
    (advanceRead _ (by decide))
  have branch18 : branchCond (extent-start) count .BLTU = decide (extent-start < count) := rfl
  simp only [branch18, decide_eq_true_eq] at w18
  have through := append begin (append w10 (append w14 w18))
  have regs18 (r : Register) (n : r ≠ .nextPC) (pc : r ≠ .PC) (x5 : r ≠ .x5)
      (x15 : r ≠ .x15) (x16 : r ≠ .x16) :
      m18.regs.get? r = p.regs.get? r :=
    (advanceKeep _ pc n x16).trans ((advanceKeep _ pc n x5).trans
      ((branchKeep pc n).trans ((advanceKeep _ pc n x5).trans (advanceKeep _ pc n x15))))
  by_cases badCount : extent-start < count
  · have fail : ¬ destinationFits k.values :=
      fun good => BitVec.not_le.mpr badCount ((capacityFit l s).mp good).2
    refine ⟨jump b m18 184, ?_, f18.jump b 184, rfl, ?_, ?_,
      fun good => (fail good).elim, fun good => (fail good).elim⟩
    · simp only [if_pos badCount] at through
      simpa only [capacityTrace, badStartEq, badCountEq, if_neg badStart, if_pos badCount, List.append_nil] using through
    · rw [if_pos fail]
      exact jumpPC _ _ _
    · intro r next pc x5 x15 x16
      exact (branchKeep pc next).trans (regs18 r next pc x5 x15 x16)
  have fit : destinationFits k.values :=
    (capacityFit l s).mpr ⟨BitVec.not_lt.mp badStart, BitVec.not_lt.mp badCount⟩
  simp only [if_neg badCount] at through
  let m22 := jump b m18 22
  have f22 : Stable s m22 := f18.jump b 22
  have w22 := site22 h f22.framed (jumpPC b m18 22)
    ((branchKeep (by decide) (by decide)).trans (advanceRead _ (by decide)))
  have final : branchCond count 0 .BEQ = decide (k.values.count = 0) := by
    unfold branchCond
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    exact BitVec.toNat_inj.symm
  simp only [final, decide_eq_true_eq] at w22
  let exit := if k.values.count = 0 then 188 else 26
  refine ⟨jump b m22 exit, ?_, f22.jump b exit, rfl, ?_, ?_, ?_, ?_⟩
  · simpa only [capacityTrace, badStartEq, badCountEq, if_neg badStart, if_neg badCount, List.append_assoc] using append through w22
  · rw [if_neg (not_not_intro fit)]
    exact jumpPC _ _ _
  · intro r next pc x5 x15 x16
    exact (branchKeep pc next).trans ((branchKeep pc next).trans (regs18 r next pc x5 x15 x16))
  · intro _
    exact (branchKeep (by decide) (by decide)).trans ((branchKeep (by decide) (by decide)).trans
      ((advanceKeep _ (by decide) (by decide) (by decide)).trans
        ((advanceKeep _ (by decide) (by decide) (by decide)).trans
          ((branchKeep (by decide) (by decide)).trans rstart6))))
  · intro _
    exact (branchKeep (by decide) (by decide)).trans ((branchKeep (by decide) (by decide)).trans
      (advanceRead _ (by decide)))

end Quic.StreamRead.RISCV64
