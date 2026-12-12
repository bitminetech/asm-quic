import Expected.QuicIdleResetARM64Entry
import Proofs.QuicIdleResetARM64Frame

namespace Quic.IdleReset.ARM64

open Arm64
open Quic.PTOPeriodUncapped (apart connectionSize)
open Quic.PTOPeriodUncapped.ARM64 (addr ptr)
open Quic.IdleReset.ARM64.Frame (apartSymm frameImage subApart write64_canRead write64_canWrite write64_readOutside)

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

theorem getWrite (s : State) (a b : BitVec 5) (v : Word) (dst : a ≠ 31#5) :
    ptr (s.writeReg64 (.gpr a) v) b = if b = a then v else ptr s b := by
  by_cases src : b = 31#5
  · subst b
    have diff : 31#5 ≠ a := fun h => dst h.symm
    simp only [ptr, State.readReg64, RegFile.read, beq_iff_eq, if_true, if_neg diff]
  · simp only [ptr, State.readReg64, State.writeReg64, RegFile.write, RegFile.read,
      beq_iff_eq, if_neg src, if_neg dst]

theorem append {p : Program} {s u t : State} {a b : List Event}
    (first : Fetched p s a u) (last : Fetched p u b t) : Fetched p s (a ++ b) t := by
  induction first with
  | done => exact last
  | next live fetch stable _ ih => exact .next live fetch stable (ih last)

theorem step1 (base : Word) (i : Nat) (v : i < words.length) (s t : State) (ins : Instr)
    (h : decode words[i] = some ins) (ip : s.pc = addr base i) (live : s.status = .Running)
    (image : HasImage base s.mem) (trans : (program base).evalInst ins s = t)
    (ob : observe s ins = event) (stable : frame t = frame s := by rfl) : Fetched (program base) s [event] t := by
  obtain ⟨alignment, enabled, instruction⟩ := image ⟨i, v⟩
  have fetched : (program base).fetchMem s.mem s.pc = some ins := by
    rw [ip]
    simp only [program, Program.fetchMem, alignment, enabled, instruction, h, Bool.not_true]
    rfl
  rw [← trans] at stable ⊢
  rw [← ob]
  exact .next live fetched stable (.done _)

theorem pcAdvance (base : Word) (i : Nat) (s : State) (ip : s.pc = addr base i) :
    s.advancePC = s.setPC (addr base (i+1)) := by
  simp [State.advancePC, State.setPC, addr, ip, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

theorem stackProperty (stk : Word) (a : stk.toNat % 16 = 0) :
    stk &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change stk.toNat &&& (2^4-1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact a

theorem alignmentFrame (s : State) (a : s.sp.toNat % 16 = 0) :
    (frameBase s).toNat % 16 = 0 := by
  unfold frameBase
  rw [BitVec.toNat_sub]
  have bounded := s.sp.isLt
  change (2^64 - 64 + s.sp.toNat) % 2^64 % 16 = 0
  omega

theorem regularStore (base : Word) (s : State) (src : BitVec 5) (off : Word)
    (align : s.spAligned = true) (permit : s.mem.canWrite (s.sp + off) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr src) (.Offset .sp off)) s =
      (s.setMem (s.mem.write64 (s.sp + off) (ptr s src))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [align]
  change (if !(s.mem.canWrite (s.sp + off) 8) then _ else _) = _
  rw [permit]
  rfl

theorem storedPair (base : Word) (s : State) (a b : BitVec 5) (offset : Word)
    (align : s.spAligned = true) (lo : s.mem.canWrite (s.sp + offset) 8 = true)
    (hi : s.mem.canWrite (s.sp + offset + 8) 8 = true) :
    (program base).evalInst (.stp .W64 (.gpr a) (.gpr b) (.Offset .sp offset)) s =
      (s.setMem ((s.mem.write64 (s.sp + offset) (ptr s a)).write64 (s.sp + offset + 8) (ptr s b))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [align]
  change (if !(s.mem.canWrite (s.sp + offset) 8 && s.mem.canWrite (s.sp + offset + 8) 8) then _ else _) = _
  rw [lo, hi]
  rfl

theorem savedPair (base : Word) (s : State)
    (align : s.spAligned = true) (lo : s.mem.canWrite (frameBase s) 8 = true)
    (hi : s.mem.canWrite (frameBase s + 8) 8 = true) :
    (program base).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-64))) s =
      (((s.setMem ((s.mem.write64 (frameBase s) (ptr s 29)).write64 (frameBase s+8) (ptr s 30))).writeReg64 .sp (frameBase s)).advancePC) := by
  change (if !s.spAligned then _ else _) = _
  rw [align]
  change (if !(s.mem.canWrite (s.sp + (-64#64)) 8 && s.mem.canWrite (s.sp + (-64#64) + 8) 8)
    then _ else _) = _
  change s.mem.canWrite (s.sp - 64#64) 8 = true at lo
  change s.mem.canWrite (s.sp - 64#64 + 8) 8 = true at hi
  rw [← BitVec.sub_eq_add_neg, lo, hi]
  change (((s.setMem ((s.mem.write64 (s.sp + -64#64) (ptr s 29)).write64 (s.sp + -64#64 + 8)
    (ptr s 30))).writeReg64 .sp (s.sp + -64#64)).advancePC) = _
  rw [← BitVec.sub_eq_add_neg]
  rfl

theorem loadedWord (base : Word) (s : State) (d b : BitVec 5) (off : Word)
    (allowed : s.mem.canRead (ptr s b + off) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr b) off)) s =
      (s.writeReg64 (.gpr d) (s.mem.read64 (ptr s b + off))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, Memory.readSized, show s.mem.canRead (s.readReg64 (.gpr b) + off) 8 = true from allowed,
    State.writeReg, ptr]

theorem disjointSaved (s : State) {p : Word} {n : Nat}
    (separate : apart p n (frameBase s) 64) :
    ∀ store ∈ saveWords s, apart p n store.1 8 := by
  have item (i : Nat) (hi : i ≤ 56) :
      apart p n (frameBase s + BitVec.ofNat 64 i) 8 := by
    simpa only [BitVec.add_zero] using
      subApart separate (i := 0) (j := i) (m := n) (n := 8) (by omega) (by omega)
  intro w member
  simp only [saveWords, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · simpa only [BitVec.add_zero] using item 0 (by decide)
  · exact item 8 (by decide)
  · exact item 16 (by decide)
  · exact item 24 (by decide)
  · exact item 32 (by decide)

theorem readStable (m : Memory) (stores : List (Word × Word)) (p : Word)
    (ha : ∀ w ∈ stores, apart p 8 w.1 8) :
    (storeWords m stores).read64 p = m.read64 p := by
  induction stores generalizing m with
  | nil => rfl
  | cons w rest ih =>
    change (storeWords (m.write64 w.1 w.2) rest).read64 p = _
    rw [ih _ (fun x h => ha x (by simp [h])), write64_readOutside _ _ _ _ (ha w (by simp))]

theorem readable (m : Memory) (stores : List (Word × Word)) (p : Word)
    (h : m.canRead p 8 = true) : (storeWords m stores).canRead p 8 = true := by
  induction stores generalizing m with
  | nil => exact h
  | cons w rest ih => exact ih (m.write64 w.1 w.2) (write64_canRead _ _ _ _ _ h)

theorem save_equal : SaveExpected := by
  intro base s h
  let f := frameBase s
  let m1 := (s.mem.write64 f (ptr s 29)).write64 (f+8) (ptr s 30)
  let m2 := (m1.write64 (f+16) (ptr s 0)).write64 (f+24) (ptr s 1)
  let m3 := m2.write64 (f+32) (ptr s 2)
  let q1 := ((s.setMem m1).writeReg64 .sp f).setPC (addr base 1)
  let q2 := (q1.writeReg64 (.gpr 29) f).setPC (addr base 2)
  let q3 := (q2.setMem m2).setPC (addr base 3)
  let q4 := (q3.setMem m3).setPC (addr base 4)
  let q5 := (q4.writeReg64 (.gpr 9) (inputs s).localUs).setPC (addr base 5)
  let q6 := (q5.writeReg64 (.gpr 10) (inputs s).peerMs).setPC (addr base 6)
  have ip0 : s.pc = addr base 0 := by simpa [addr] using h.pc
  have wa0 : s.mem.canWrite f 8 = true := by simpa [f] using h.stackWrite ⟨0, by decide⟩
  have frameA : q1.spAligned = true := by
    change ((f &&& 15#64) == 0#64) = true
    rw [stackProperty _ (alignmentFrame s h.alignedStack)]
    rfl
  have allow (n : Fin 8) :
      m1.canWrite (f + BitVec.ofNat 64 (8*n.val)) 8 = true := by
    simp only [m1, write64_canWrite]
    exact h.stackWrite n
  have code1 : HasImage base m1 := frameImage _ ((saveWords s).take 2) h.image
    (fun w hw => disjointSaved s h.codeStack w (List.mem_of_mem_take hw))
  have code2 : HasImage base m2 := frameImage _ ((saveWords s).take 4) h.image
    (fun w hw => disjointSaved s h.codeStack w (List.mem_of_mem_take hw))
  have code3 : HasImage base m3 := frameImage _ (saveWords s) h.image (disjointSaved s h.codeStack)
  have step0 : Fetched (program base) s [(addr base 0, [], [(f, 16)])] q1 := by
    refine step1 base 0 (by decide) s q1 (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-64)))
      (by decide +kernel) ip0 h.live h.image ?_ ?_
    · rw [savedPair _ _ (by simp [State.spAligned, stackProperty _ h.alignedStack]) wa0
        (h.stackWrite ⟨1, by decide⟩)]
      exact pcAdvance base 0 _ ip0
    · change (s.pc, [], [(s.sp + -64#64, 16)]) = _
      rw [ip0, ← BitVec.sub_eq_add_neg]
      rfl
  have step1' : Fetched (program base) q1 [plain base 1] q2 := by
    refine step1 base 1 (by decide) q1 q2 (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false)
      (by decide +kernel) rfl h.live code1 ?_ rfl
    have unchanged : (AddWithCarry64 f 0 false).1 = f := by
      change (0#65 + (0#65 + f.setWidth 65)).setWidth 64 = f
      simp only [BitVec.zero_add]
      bv_omega
    change (q1.writeReg64 (.gpr 29) (AddWithCarry64 f 0 false).1).advancePC = _
    rw [unchanged]
    exact pcAdvance base 1 _ rfl
  have step2 : Fetched (program base) q2 [(addr base 2, [], [(f+16, 16)])] q3 := by
    refine step1 base 2 (by decide) q2 q3 (.stp .W64 (.gpr 0) (.gpr 1) (.Offset .sp 16))
      (by decide +kernel) rfl h.live code1 ?_ rfl
    rw [storedPair base q2 0 1 16 frameA (allow ⟨2, by decide⟩)
      (by change m1.canWrite (f+16+8) 8 = true
          rw [BitVec.add_assoc, show (16 : Word) + 8 = 24 by decide]
          exact allow ⟨3, by decide⟩)]
    rw [pcAdvance base 2 _ rfl]
    change (q2.setMem ((m1.write64 (f+16) (ptr s 0)).write64 (f+16+8) (ptr s 1))).setPC (addr base 3) = _
    rw [BitVec.add_assoc, show (16 : Word) + 8 = 24 by decide]
  have step3 : Fetched (program base) q3 [(addr base 3, [], [(f+32, 8)])] q4 := by
    refine step1 base 3 (by decide) q3 q4 (.str .X64 (.gpr 2) (.Offset .sp 32))
      (by decide +kernel) rfl h.live code2 ?_ rfl
    rw [regularStore base q3 2 32 frameA]
    · exact pcAdvance base 3 _ rfl
    · change m2.canWrite (f+32) 8 = true
      simpa only [m2, write64_canWrite] using allow ⟨4, by decide⟩
  have allowed (off : Word) (mem : off ∈ [localOffset, peerOffset]) :
      m3.canRead (ptr s 0 + off) 8 = true :=
    readable s.mem (saveWords s) _ (h.connRead off (by simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢; exact mem.elim Or.inl (fun m => Or.inr (Or.inl m))))
  have reads (off : Word) (n : Nat) (eq : off = BitVec.ofNat 64 n)
      (fit : n+8 ≤ connectionSize) : m3.read64 (ptr s 0 + off) = s.mem.read64 (ptr s 0 + off) := by
    rw [eq]
    apply readStable s.mem (saveWords s)
    apply disjointSaved
    simpa only [BitVec.add_zero] using
      subApart h.connStack (i := n) (j := 0) (m := 8) (n := 64) fit (by decide)
  have step4 : Fetched (program base) q4 [(addr base 4, [(ptr s 0+localOffset, 8)], [])] q5 := by
    refine step1 base 4 (by decide) q4 q5 (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 0x910))
      (by decide +kernel) rfl h.live code3 ?_ rfl
    rw [loadedWord base q4 9 0 0x910 (allowed localOffset (by simp)), pcAdvance base 4 _ rfl]
    change (q4.writeReg64 (.gpr 9) (m3.read64 (ptr s 0 + localOffset))).setPC (addr base 5) = _
    rw [reads localOffset 0x910 rfl (by decide)]
    rfl
  have step5 : Fetched (program base) q5 [(addr base 5, [(ptr s 0+peerOffset, 8)], [])] q6 := by
    refine step1 base 5 (by decide) q5 q6 (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 0) 0x7f8))
      (by decide +kernel) rfl h.live code3 ?_ rfl
    rw [loadedWord base q5 10 0 0x7f8 (allowed peerOffset (by simp)), pcAdvance base 5 _ rfl]
    change (q5.writeReg64 (.gpr 10) (m3.read64 (ptr s 0 + peerOffset))).setPC (addr base 6) = _
    rw [reads peerOffset 0x7f8 rfl (by decide)]
    rfl
  refine ⟨q6, append step0 (append step1' (append step2 (append step3 (append step4 step5)))),
    rfl, h.live, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro i hi9 hi10 hi29
  change ptr (q5.writeReg64 (.gpr 10) (inputs s).peerMs) i = _
  rw [getWrite q5 10 i _ (by decide), if_neg hi10]
  change ptr (q4.writeReg64 (.gpr 9) (inputs s).localUs) i = _
  rw [getWrite q4 9 i _ (by decide), if_neg hi9]
  change ptr (q1.writeReg64 (.gpr 29) f) i = _
  rw [getWrite q1 29 i _ (by decide), if_neg hi29]
  rfl

end Quic.IdleReset.ARM64
