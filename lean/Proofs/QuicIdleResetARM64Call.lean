import Expected.QuicIdleResetARM64Call
import Proofs.QuicIdleResetARM64Entry
import Proofs.QuicIdleResetARM64Select

namespace Quic.IdleReset.ARM64

open Arm64
open Quic.PTOPeriodUncapped (apart extent connectionSize varianceOffset smoothOffset delayOffset countOffset)
open Quic.PTOPeriodUncapped.ARM64 (addr ptr)
open Quic.IdleReset.ARM64.Frame (frameImage subApart word_roundtrip separateOffset)

set_option maxRecDepth 5000
set_option maxHeartbeats 4500000

private theorem regLt (r : BitVec 5) (bound : 12 ≤ r.toNat) (n : Nat) (h : n < 12) :
    r ≠ BitVec.ofNat 5 n := by
  intro eq
  rw [eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^5)] at bound
  omega

theorem selection (base : Word) (s : State) (e : Entry base s) : ∃ t, Selected base s t := by
  obtain ⟨u, uf, upc, ul, us, um, uloc, upeer, ux29, ur⟩ := save_equal base s e
  have uimg : HasImage base u.mem := by
    rw [um]
    exact frameImage s.mem (saveWords s) e.image (disjointSaved s e.codeStack)
  obtain ⟨t, tf, tpc, tl, tv, tm, ts, tr⟩ := select_equal base u upc ul uimg
  rw [uloc, upeer] at tf tv
  refine ⟨t, append uf tf, tpc, tl, ts.trans us, tm.trans um, tv, ?_, ?_, ?_, ?_⟩
  · exact (tr 0 (by decide) (by decide)).trans (ur 0 (by decide) (by decide) (by decide))
  · exact (tr 29 (by decide) (by decide)).trans ux29
  · exact (tr 30 (by decide) (by decide)).trans (ur 30 (by decide) (by decide) (by decide))
  · intro r bound h
    exact (tr r (regLt r bound 10 (by decide)) (regLt r bound 11 (by decide))).trans
      (ur r (regLt r bound 9 (by decide)) (regLt r bound 10 (by decide)) h)

private theorem armAdd (a b : Word) : (AddWithCarry64 a b false).1 = a+b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  simp [BitVec.setWidth_add, BitVec.add_comm]

theorem addStack (base : Word) (idx : Nat) (s : State) (a : BitVec 5) (imm : BitVec 12)
    (pc : s.pc = addr base idx) :
    (program base).evalInst (.addSubImm .W64 .ADD (.gpr a) .sp imm false) s =
      (s.writeReg64 (.gpr a) (s.sp + imm.zeroExtend 64)).setPC (addr base (idx+1)) := by
  change (s.writeReg64 (.gpr a) (AddWithCarry64 s.sp (imm.zeroExtend 64) false).1).advancePC = _
  rw [armAdd]
  exact pcAdvance base idx _ pc

theorem stackSlot (s : State) (i : Nat) (e : extent (frameBase s) 64) (bound : i+8 ≤ 64)
    (aligned : i % 8 = 0) : extent (frameBase s + BitVec.ofNat 64 i) 8 := by
  obtain ⟨a, b⟩ := e
  have limit : i < 2^64 := by omega
  have fit : (frameBase s).toNat + i < 2^64 := by omega
  unfold extent
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt limit, Nat.mod_eq_of_lt fit]
  omega

theorem slotEq (s : State) (e : s.sp.toNat % 16 = 0) (h : 64 ≤ s.sp.toNat) :
    extent (frameBase s) 64 := by
  have f := alignmentFrame s e
  have ss := s.sp.isLt
  unfold extent frameBase at *
  rw [BitVec.toNat_sub]
  change ((2^64 - 64 + s.sp.toNat) % 2^64) % 8 = 0 ∧
    ((2^64 - 64 + s.sp.toNat) % 2^64) + 64 ≤ 2^64
  omega

theorem apartFrame (s : State) {a : Word} {n : Nat} (h : apart a n (frameBase s) 64)
    (i : Nat) (hi : i+8 ≤ 64) : apart a n (frameBase s + BitVec.ofNat 64 i) 8 := by
  simpa only [BitVec.add_zero] using subApart h (i := 0) (j := i) (m := n) (n := 8) (by omega) hi

theorem disjointCall (s : State) {a : Word} {n : Nat} (h : apart a n (frameBase s) 64) :
    ∀ w ∈ callWords s, apart a n w.1 8 := by
  intro w hw
  rw [callWords, List.mem_append] at hw
  rcases hw with saved | extra
  · exact disjointSaved s h w saved
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at extra
    rcases extra with rfl | rfl
    · exact apartFrame s h 40 (by decide)
    · exact apartFrame s h 48 (by decide)

theorem prepare_call : CallExpected := by
  intro base s e active
  obtain ⟨u, before, upc, ulive, usp, umem, uval, uc, ux29, ux30, ur⟩ := selection base s e
  let f := frameBase s
  let m := storeWords s.mem (callWords s)
  let q22 := u.setPC (addr base 22)
  let q23 := (q22.writeReg64 (.gpr 9) 2).setPC (addr base 23)
  let q24 := (q23.setMem m).setPC (addr base 24)
  let q25 := (q24.writeReg64 .x1 (f+48)).setPC (addr base 25)
  let q26 := (q25.writeReg64 .x2 (f+56)).setPC (addr base 26)
  let t := (q26.writeReg64 .lr (resume base)).setPC (ptoBase base)
  have img0 : HasImage base u.mem := by
    rw [umem]
    exact frameImage _ (saveWords s) e.image (disjointSaved s e.codeStack)
  have img1 : HasImage base m :=
    frameImage _ (callWords s) e.image (disjointCall s e.codeStack)
  have step21 : Fetched (program base) u [plain base 21] q22 := by
    refine step1 base 21 (by decide) u q22 (.cbz .W64 false (.gpr 10) 92) (by decide +kernel)
      upc ulive img0 ?_ (by simp [observe, PTOPeriodUncapped.ARM64.observe, plain, upc])
    change (if ptr u 10 == 0#64 then _ else u.advancePC) = _
    have nz : ¬(ptr u 10 == 0#64) = true := fun p => active (uval ▸ beq_iff_eq.mp p)
    rw [if_neg nz]
    exact pcAdvance base 21 u upc
  have step22 : Fetched (program base) q22 [plain base 22] q23 := by
    refine step1 base 22 (by decide) q22 q23 (.moveWide .W64 .MOVZ (.gpr 9) 2 0)
      (by decide +kernel) rfl ulive img0 ?_ rfl
    exact pcAdvance base 22 _ rfl
  have allow (i : Fin 8) :
      u.mem.canWrite (f + BitVec.ofNat 64 (8*i.val)) 8 = true := by
    rw [umem]
    exact (Quic.IdleReset.ARM64.Frame.statePerm _ _ _ _).trans (e.stackWrite i)
  have aligned : q23.spAligned = true := by
    change ((u.sp &&& 15#64) == 0#64) = true
    rw [usp, stackProperty _ (alignmentFrame s e.alignedStack)]
    rfl
  have step23 : Fetched (program base) q23 [(addr base 23, [], [(f+40, 16)])] q24 := by
    refine step1 base 23 (by decide) q23 q24 (.stp .W64 (.gpr 10) (.gpr 9) (.Offset .sp 40))
      (by decide +kernel) rfl ulive img0 ?_ ?_
    · have w40 : q23.mem.canWrite (q23.sp+40) 8 = true := by
        change u.mem.canWrite (u.sp+40) 8 = true
        rw [usp]
        exact allow ⟨5, by decide⟩
      have w48 : q23.mem.canWrite (q23.sp+40+8) 8 = true := by
        change u.mem.canWrite (u.sp+40+8) 8 = true
        rw [usp, BitVec.add_assoc, show (40 : Word)+8 = 48 by decide]
        exact allow ⟨6, by decide⟩
      rw [storedPair base q23 10 9 40 aligned w40 w48, pcAdvance base 23 _ rfl]
      change (q23.setMem ((u.mem.write64 (u.sp+40) (ptr u 10)).write64 (u.sp+40+8) 2)).setPC _ = _
      rw [usp, umem, uval, BitVec.add_assoc, show (40 : Word)+8 = 48 by decide]
      rfl
    · change (addr base 23, [], [(u.sp+40, 16)]) = _
      rw [usp]
  have step24 : Fetched (program base) q24 [plain base 24] q25 := by
    refine step1 base 24 (by decide) q24 q25 (.addSubImm .W64 .ADD .x1 .sp 48 false)
      (by decide +kernel) rfl ulive img1 ?_ rfl
    change (program base).evalInst (.addSubImm .W64 .ADD (.gpr 1) .sp 48 false) q24 = _
    rw [addStack base 24 q24 1 48 rfl]
    change (q24.writeReg64 .x1 (u.sp+48)).setPC _ = _
    rw [usp]
  have step25 : Fetched (program base) q25 [plain base 25] q26 := by
    refine step1 base 25 (by decide) q25 q26 (.addSubImm .W64 .ADD .x2 .sp 56 false)
      (by decide +kernel) rfl ulive img1 ?_ rfl
    change (program base).evalInst (.addSubImm .W64 .ADD (.gpr 2) .sp 56 false) q25 = _
    rw [addStack base 25 q25 2 56 rfl]
    change (q25.writeReg64 .x2 (u.sp+56)).setPC _ = _
    rw [usp]
  have step26 : Fetched (program base) q26 [plain base 26] t := by
    refine step1 base 26 (by decide) q26 t (.bl (-968)) (by decide +kernel) rfl ulive img1 ?_ rfl
    change (q26.writeReg64 .lr (addr base 26+4)).setPC (addr base 26 + (-968)) = _
    change _ = (q26.writeReg64 .lr (resume base)).setPC (ptoBase base)
    unfold resume ptoBase addr
    simp only [BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have sp : t.sp = f := usp
  have tconn : ptr t 0 = ptr s 0 := uc
  have t29 : ptr t 29 = f := ux29
  have extentFrame := slotEq s e.alignedStack e.stackLarge
  have ptoImage : Quic.PTOPeriodUncapped.ARM64.HasImage (ptoBase base) m :=
    frameImage _ (callWords s) e.ptoImage (disjointCall s e.ptoStack)
  have readSpace : m.canRead (f+48) 8 = true :=
    readable _ _ _ (e.stackRead ⟨6, by decide⟩)
  have create (off : Word)
      (h : off ∈ [varianceOffset, smoothOffset, delayOffset, countOffset]) :
      m.canRead (ptr s 0 + off) 8 = true :=
    readable _ _ _ (e.connRead off (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      exact Or.inr (Or.inr h)))
  have rAlign : (resume base).toNat % 4 = 0 := (e.image ⟨27, by decide⟩).1
  have entry : Quic.PTOPeriodUncapped.ARM64.Entry (ptoBase base) t := by
    refine ⟨ptoImage, rfl, ulive, sp.symm ▸ alignmentFrame s e.alignedStack, rAlign, tconn.symm ▸ e.connExtent,
      stackSlot s 48 extentFrame (by decide) (by decide), stackSlot s 56 extentFrame (by decide) (by decide),
      tconn.symm ▸ apartFrame s e.connStack 48 (by decide),
      tconn.symm ▸ apartFrame s e.connStack 56 (by decide),
      separateOffset f (i := 48) (j := 56) (m := 8) (n := 8) (by decide) (by decide),
      apartFrame s e.ptoStack 56 (by decide), readSpace, ?_, ?_, ?_, ?_, ?_⟩
    · exact tconn.symm ▸ create varianceOffset (by simp)
    · exact tconn.symm ▸ create smoothOffset (by simp)
    · exact tconn.symm ▸ create delayOffset (by simp)
    · exact tconn.symm ▸ create countOffset (by simp)
    · exact (Quic.IdleReset.ARM64.Frame.statePerm _ _ _ _).trans (e.stackWrite ⟨7, by decide⟩)
  have leafIn : Quic.PTOPeriodUncapped.ARM64.inputs t = ptoInputs (inputs s) := by
    have same (n : Nat) (small : n + 8 ≤ connectionSize) :
        m.read64 (ptr s 0 + BitVec.ofNat 64 n) = s.mem.read64 (ptr s 0 + BitVec.ofNat 64 n) := by
      apply readStable s.mem (callWords s)
      apply disjointCall
      simpa only [BitVec.add_zero] using
        subApart e.connStack (i := n) (j := 0) (m := 8) (n := 64) small (by decide)
    change Quic.PTOPeriodUncapped.readInputs m.read64 ⟨ptr t 0, f+48, f+56⟩ = _
    rw [tconn]
    simp only [Quic.PTOPeriodUncapped.readInputs, ptoInputs, inputs]
    rw [show m.read64 (f+48) = 2 from word_roundtrip _ _ _]
    change (⟨2, m.read64 (ptr s 0 + BitVec.ofNat 64 2272), m.read64 (ptr s 0 + BitVec.ofNat 64 2280),
      m.read64 (ptr s 0 + BitVec.ofNat 64 2096), m.read64 (ptr s 0 + BitVec.ofNat 64 2296)⟩ :
      Quic.PTOPeriodUncapped.PublicWords) = _
    rw [same 2272 (by decide), same 2280 (by decide), same 2096 (by decide), same 2296 (by decide)]
    rfl
  refine ⟨t, append before (append step21 (append step22 (append step23
    (append step24 (append step25 step26))))), entry, leafIn, rfl, tconn, rfl, rfl, sp, t29, rfl, ?_⟩
  · intro r bound h29 h30
    change ptr (q26.writeReg64 (.gpr 30) (resume base)) r = _
    rw [getWrite q26 30 r _ (by decide), if_neg h30]
    change ptr (q25.writeReg64 (.gpr 2) (f+56)) r = _
    rw [getWrite q25 2 r _ (by decide), if_neg (show r ≠ 2 from regLt r bound 2 (by decide))]
    change ptr (q24.writeReg64 (.gpr 1) (f+48)) r = _
    rw [getWrite q24 1 r _ (by decide), if_neg (show r ≠ 1 from regLt r bound 1 (by decide))]
    change ptr (q22.writeReg64 (.gpr 9) 2) r = _
    rw [getWrite q22 9 r _ (by decide), if_neg (show r ≠ 9 from regLt r bound 9 (by decide))]
    exact ur r bound h29

end Quic.IdleReset.ARM64
