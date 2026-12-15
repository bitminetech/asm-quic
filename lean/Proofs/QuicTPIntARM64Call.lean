import Expected.QuicTPIntARM64Call
import Proofs.QuicTPIntARM64Finish
import Proofs.QuicTPIntARM64Prefix

namespace Quic.TPInt.ARM64
open Arm64
open Linked (Word)
open Quic.CloseTimer.ARM64 (word_roundtrip write64_canRead write64_canWrite write64_readOutside)

set_option maxHeartbeats 3000000

private def slotReg (j : Nat) : BitVec 5 := BitVec.ofNat 5 (if j < 2 then 29+j else 17+j)

private def prologueMem (s : State) (width : Word) :=
  (writeWords s.mem (saveWords s)).write64 (stackBase s + 24) width

private theorem savesLayout (s : State) :
    saveWords s = (List.range 12).map (fun j => (copyAt (stackBase s) (80+8*j), ptr s (slotReg j))) := by
  have start : saveBase s = stackBase s + 80 := by unfold saveBase stackBase; bv_omega
  simp [saveWords, start, slotReg, copyAt, List.range_succ, BitVec.add_assoc]

private theorem inStackSave (s : State) (w : Word × Word) (hw : w ∈ saveWords s)
    (a : Word) (inside : InSpan a w.1 8) : InSpan a (stackBase s) 176 := by
  rw [savesLayout] at hw
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
  have jb := List.mem_range.mp hj
  obtain ⟨i, hi, eq⟩ := inside
  exact ⟨80+8*j+i, by omega, by simpa [copyAt, BitVec.ofNat_add, BitVec.add_assoc] using eq⟩

private theorem writesFrame (m : Memory) (xs : List (Word × Word)) (a : Word)
    (h : ∀ w ∈ xs, ¬ InSpan a w.1 8) : (writeWords m xs).cells a = m.cells a := by
  induction xs generalizing m with
  | nil => rfl
  | cons w ws ih =>
    change (writeWords (m.write64 w.1 w.2) ws).cells a = _
    exact (ih _ (fun u hu => h u (List.mem_cons_of_mem _ hu))).trans
      (frameWord _ _ _ _ (h w (List.mem_cons_self)))

private theorem prologueOutside (s : State) (width a : Word) (out : ¬ InSpan a (stackBase s) 176) :
    (prologueMem s width).cells a = s.mem.cells a := by
  unfold prologueMem
  rw [frameWord, writesFrame]
  · exact fun w hw hin => out (inStackSave s w hw a hin)
  · intro ⟨j, hj, eq⟩
    exact out ⟨24+j, by omega, by simpa [copyAt, BitVec.ofNat_add, BitVec.add_assoc] using eq⟩

private theorem writesReadPerm (m : Memory) (xs : List (Word × Word)) (a : Word) (k : Nat)
    (h : m.canRead a k = true) : (writeWords m xs).canRead a k = true := by
  induction xs generalizing m with
  | nil => exact h
  | cons w ws ih => exact ih _ (write64_canRead _ _ _ _ _ h)

private theorem prologueRead (s : State) (width a : Word) (k : Nat)
    (h : s.mem.canRead a k = true) : (prologueMem s width).canRead a k = true := by
  exact write64_canRead _ _ _ _ _ (writesReadPerm _ _ _ _ h)

private theorem writesWritable (m : Memory) (xs : List (Word × Word)) (a : Word) (k : Nat) :
    (writeWords m xs).canWrite a k = m.canWrite a k := by
  induction xs generalizing m with
  | nil => rfl
  | cons w ws ih =>
    change (writeWords (m.write64 w.1 w.2) ws).canWrite a k = _
    rw [ih, write64_canWrite]

private theorem prologueWritable (s : State) (width a : Word) (k : Nat) :
    (prologueMem s width).canWrite a k = s.mem.canWrite a k := by
  unfold prologueMem
  rw [write64_canWrite, writesWritable]

private theorem smallApart (a : Word) (i j : Nat) (ib : i+8 ≤ 176) (jb : j+8 ≤ 176)
    (neq : i+8 ≤ j ∨ j+8 ≤ i) : apart (copyAt a i) 8 (copyAt a j) 8 := by
  intro k hk l hl eq
  simp only [copyAt, BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  have cancel : BitVec.ofNat 64 (i+k) = BitVec.ofNat 64 (j+l) := by bv_omega
  have vals := congrArg BitVec.toNat cancel
  simp only [BitVec.toNat_ofNat] at vals
  omega

private theorem writesReadAt (m : Memory) (a : Word) (js : List Nat) (j : Nat)
    (h : j ∈ js) (nd : js.Nodup) (bound : ∀ i ∈ js, i < 12) (v : Nat → Word) :
    (writeWords m (js.map (fun i => (copyAt a (80+8*i), v i)))).read64
      (copyAt a (80+8*j)) = v j := by
  induction js generalizing m with
  | nil => simp at h
  | cons i js ih =>
    change (writeWords (m.write64 (copyAt a (80+8*i)) (v i))
      (js.map (fun l => (copyAt a (80+8*l), v l)))).read64 _ = _
    have nd' := List.nodup_cons.mp nd
    rcases List.mem_cons.mp h with rfl | tail
    · have hold (m : Memory) (ys : List Nat)
          (hb : ∀ l ∈ ys, l < 12 ∧ l ≠ j) :
          (writeWords m (ys.map (fun l => (copyAt a (80+8*l), v l)))).read64 (copyAt a (80+8*j)) =
            m.read64 (copyAt a (80+8*j)) := by
        induction ys generalizing m with
        | nil => rfl
        | cons l ys hy =>
          change (writeWords (m.write64 (copyAt a (80+8*l)) (v l))
            (ys.map (fun q => (copyAt a (80+8*q), v q)))).read64 (copyAt a (80+8*j)) = _
          rw [hy _ (fun q hq => hb q (List.mem_cons_of_mem _ hq))]
          have ⟨lb, ne⟩ := hb l (List.mem_cons_self)
          have jb := bound j (List.mem_cons_self)
          exact write64_readOutside _ _ _ _ (smallApart a _ _ (by omega) (by omega) (by omega))
      rw [hold _ _ (fun l hl => ⟨bound l (List.mem_cons_of_mem _ hl),
        fun eq => nd'.1 (eq ▸ hl)⟩), word_roundtrip]
    · exact ih _ tail nd'.2 (fun l hl => bound l (List.mem_cons_of_mem _ hl))

private theorem prologueSave (s : State) (width : Word) (j : Nat) (jb : j < 12) :
    (prologueMem s width).read64 (copyAt (stackBase s) (80+8*j)) = ptr s (slotReg j) := by
  unfold prologueMem
  rw [write64_readOutside, savesLayout]
  · exact writesReadAt _ _ _ j (List.mem_range.mpr jb) (List.nodup_range)
      (fun _ h => List.mem_range.mp h) (fun j => ptr s (slotReg j))
  · exact smallApart _ _ 24 (by omega) (by decide) (Or.inr (by omega))

private theorem prologueImage (base : Word) (s : State) (width : Word)
    (ws : List (BitVec 32)) (sep : apart base (4*ws.length) (stackBase s) 176)
    (image : imageOf ws base s.mem) : imageOf ws base (prologueMem s width) := by
  apply outsideImage ws base _ image
  intro j hj
  apply prologueOutside
  intro ⟨i, hi, eq⟩
  exact sep j hj i hi eq

private theorem disjointSub (s : State) (a : Word) (outside : ¬ InSpan a (stackBase s) 176)
    (i k : Nat) (bound : i+k ≤ 176) : ¬ InSpan a (copyAt (stackBase s) i) k := by
  intro ⟨j, hj, eq⟩
  exact outside ⟨i+j, by omega, by simpa [copyAt, BitVec.ofNat_add, BitVec.add_assoc] using eq⟩

private theorem validCongr {α : Type} (f : (x : Word) → x.toNat < 2^62 → α)
    {x y : Word} (eq : x = y) (hx : x.toNat < 2^62) (hy : y.toNat < 2^62) :
    f x hx = f y hy := by
  subst y
  rfl

theorem call_equal : CallExpected := by
  intro base s e
  obtain ⟨v, u, widthTrace, prefixExec, widthCall, um, _, upc, usp, ulive, u18, u19, u20, u21, u22, vpre, v0, v1, v30, vinput⟩ :=
    through_width_equal base s e.toPrefixEntry
  let id := UInt64.ofBitVec (s.mem.read64 (ptr s 0))
  let value := UInt64.ofBitVec (s.mem.read64 (ptr s 1))
  let available := UInt64.ofBitVec (s.mem.read64 (ptr s 2))
  let lengthWord := Quic.TPInt.widthWord value e.valueBound
  let wi := Quic.Vput.encode id e.idBound
  let wl := Quic.Vput.encode lengthWord (Quic.TPInt.widthWord_valid value e.valueBound)
  let wv := Quic.Vput.encode value e.valueBound
  let wire := (wi ++ wl) ++ wv
  change u.mem = prologueMem s lengthWord.toBitVec at um
  have ud : (ptr u 20).toNat < 2^62 := u20.symm ▸ e.idBound
  have uv : (ptr u 19).toNat < 2^62 := u19.symm ▸ e.valueBound
  have uw : u.mem.read64 (u.sp+24) =
      (Quic.TPInt.widthWord (UInt64.ofBitVec (ptr u 19)) uv).toBitVec := by
    rw [usp, um]
    exact (word_roundtrip _ _ _).trans
      (validCongr (fun x h => (Quic.TPInt.widthWord (UInt64.ofBitVec x) h).toBitVec)
        u19.symm e.valueBound uv)
  have ua := lowerStackAligned s e.stackAligned
  have uf : ScratchFrame base u.sp u.mem := by
    rw [usp, um]
    refine ⟨prologueImage base s _ words e.codeStack e.image, ?_, e.codeStack, e.writerStack,
      fun i k hk => prologueRead _ _ _ _ (e.stackRead i k hk), ?_, ua, ?_, e.writerExtent⟩
    · exact prologueImage (writerBase base) s _ Quic.Vput.ARM64.words e.writerStack e.writerImage
    · intro i k hk
      rw [prologueWritable]
      exact e.stackWrite i k hk
    · unfold stackBase
      rw [BitVec.toNat_sub]
      change (2^64 - 176 + s.sp.toNat) % 2^64 + 176 ≤ 2^64
      have := e.stackExtent
      have := s.sp.isLt
      omega
  obtain ⟨h, a, b, c, d, f, g, bridge0, call0, bridge1, call1, bridge2, call2, bridge3,
    hpc, hlive, hsp, hf, h18, h21, h22, h1, hlen, hbytes, hframe, asp, csp, fsp, bsp, acur, ccur, fcur⟩ :=
      staging_equal base u ud uv uf upc ulive uw
  have ei : Quic.Vput.encode (UInt64.ofBitVec (ptr u 20)) ud = wi :=
    validCongr (fun x h => Quic.Vput.encode (UInt64.ofBitVec x) h) u20 ud e.idBound
  have ev : Quic.Vput.encode (UInt64.ofBitVec (ptr u 19)) uv = wv :=
    validCongr (fun x h => Quic.Vput.encode (UInt64.ofBitVec x) h) u19 uv e.valueBound
  have el : Quic.Vput.encode (Quic.TPInt.widthWord (UInt64.ofBitVec (ptr u 19)) uv)
      (Quic.TPInt.widthWord_valid (UInt64.ofBitVec (ptr u 19)) uv) = wl :=
    validCongr (fun x h =>
      Quic.Vput.encode (Quic.TPInt.widthWord (UInt64.ofBitVec x) h)
        (Quic.TPInt.widthWord_valid (UInt64.ofBitVec x) h)) u19 uv e.valueBound
  rw [ei] at call0
  rw [el] at call1
  rw [ev] at call2
  rw [ei, el, ev] at hlen
  have hbytes' (i : Nat) (hi : i < wire.length) : h.mem.read8 (copyAt h.sp i) = wire[i].toBitVec := by
    rw [hsp]
    simpa only [ei, el, ev] using hbytes i (by simpa only [ei, el, ev, wire] using hi)
  have hs := hsp.trans usp
  have ho := h22.trans u22
  have hc := h21.trans u21
  have ref := Quic.TPInt.reference_equal id value available e.idBound e.valueBound
  have wb : wire.length ≤ 24 := by
    have bound := ref.2.2.2.1
    simp only [wire, wi, wl, wv, lengthWord, List.length_append] at bound ⊢
    omega
  have stackMask : (h.writeReg64 .sp (h.sp+80)).spAligned = true := by
    apply stackAligned
    change (h.sp + 80).toNat % 16 = 0
    rw [BitVec.toNat_add]
    have aligned := hf.aligned
    change (h.sp.toNat + 80) % 2^64 % 16 = 0
    omega
  have hfOutside (p : Word) (out : ¬ InSpan p (stackBase s) 176) : h.mem.cells p = u.mem.cells p := by
    apply hframe
    · simpa [usp, copyAt] using disjointSub s p out 0 24 (by decide)
    · simpa [usp, copyAt] using disjointSub s p out 32 40 (by decide)
  have hwrite (i k : Nat) (hk : i+k ≤ 32) : h.mem.canWrite (copyAt (ptr h 22) i) k = true := by
    rw [ho]
    have sepByte (j : Nat) (hj : j < k) : ¬ InSpan (copyAt (copyAt (ptr s 3) i) j) (stackBase s) 176 := by
      intro ⟨n, hn, eq⟩
      apply e.stackOutput n hn (i+j) (by omega)
      simpa [copyAt, BitVec.ofNat_add, BitVec.add_assoc] using eq.symm
    have same (j : Nat) (hj : j < k) :
        h.mem.cells (copyAt (copyAt (ptr s 3) i) j) = s.mem.cells (copyAt (copyAt (ptr s 3) i) j) := by
      rw [hfOutside _ (sepByte j hj), um, prologueOutside _ _ _ (sepByte j hj)]
    rw [canWriteCells _ _ same]
    exact e.outputWrite i k hk
  have ent : FinishEntry base h wire :=
    ⟨hf.image, hpc, hlive, hlen, wb, h1.trans hsp.symm, hbytes', hwrite, hf.read, stackMask,
      by rw [hs, ho]; exact e.stackOutput, by rw [ho]; exact e.codeOutput⟩
  obtain ⟨t, finishTrace, finish, tpc, tlive, tsp, t18, regs, outcome⟩ := finish_equal base h wire ent
  have keep (i : Nat) (lo : 80 ≤ i) (hi : i+8 ≤ 176) :
      h.mem.read64 (copyAt (stackBase s) i) = u.mem.read64 (copyAt (stackBase s) i) := by
    apply read64Cells
    rw [← usp]
    intro j hj
    apply hframe
    · intro ⟨k, hk, eq⟩
      have same : BitVec.ofNat 64 (i+j) = BitVec.ofNat 64 k := by
        simp only [copyAt, BitVec.add_assoc, ← BitVec.ofNat_add] at eq
        bv_omega
      have x := congrArg BitVec.toNat same
      simp only [BitVec.toNat_ofNat] at x
      omega
    · intro ⟨k, hk, eq⟩
      have same : BitVec.ofNat 64 (i+j) = BitVec.ofNat 64 (32+k) := by
        simp only [copyAt, BitVec.add_assoc, ← BitVec.ofNat_add] at eq
        bv_omega
      have x := congrArg BitVec.toNat same
      simp only [BitVec.toNat_ofNat] at x
      omega
  rw [hs] at tpc tsp regs
  have back : t.pc = ptr s 30 := by
    rw [tpc, show stackBase s + 88 = copyAt (stackBase s) 88 by rfl, keep 88 (by decide) (by decide),
      um, show copyAt (stackBase s) 88 = copyAt (stackBase s) (80+8*1) by rfl,
      prologueSave s _ 1 (by decide)]
    rfl
  have spback : t.sp = s.sp := by rw [tsp]; unfold stackBase; bv_omega
  have regsback (i : BitVec 5) (lo : 18 ≤ i.toNat) (hi : i.toNat ≤ 30) : ptr t i = ptr s i := by
    by_cases ambient : i = 18#5
    · subst i
      exact t18.trans (h18.trans u18)
    have lo : 19 ≤ i.toNat := by bv_omega
    let j := if i.toNat < 29 then i.toNat-17 else i.toNat-29
    have jb : j < 12 := by dsimp [j]; split <;> omega
    have off : restoreOffset i.toNat = 80+8*j := by unfold restoreOffset j; split <;> omega
    have reg : slotReg j = i := by
      apply BitVec.eq_of_toNat_eq
      rw [show (slotReg j).toNat = (if j < 2 then 29+j else 17+j)%2^5 by rfl]
      unfold j
      split <;> split <;> omega
    rw [regs i lo hi, off]
    change h.mem.read64 (copyAt (stackBase s) (80+8*j)) = _
    rw [keep _ (by omega) (by omega), um, prologueSave _ _ _ jb, reg]
  rw [hc, hs, ho] at outcome
  refine ⟨v,u,a,b,c,d,f,g,h,t,widthTrace,finishTrace, ?_⟩
  refine ⟨prefixExec,widthCall,bridge0,call0,bridge1,call1,
    bridge2,call2,bridge3,finish,back,tlive,spback,regsback,?_,?_,vpre,v0,v1,v30,vinput,
    asp.trans usp,csp.trans usp,fsp.trans usp,bsp.trans usp,acur.trans usp,
    by simpa only [usp, ei] using ccur,by simpa only [usp, ei, el] using fcur,hs,ho⟩
  · have outside (p : Word) (hp : ¬ InSpan p (stackBase s) 176) : h.mem.cells p = s.mem.cells p := by
      rw [hfOutside p hp, um]
      exact prologueOutside _ _ _ hp
    change (if available.toNat < wire.length then _ else _) at outcome
    by_cases short : available.toNat < wire.length
    · rw [if_pos short] at outcome ⊢
      exact ⟨outcome.1, outcome.2.1, fun p hp => by rw [outcome.2.2, outside p hp]⟩
    · rw [if_neg short] at outcome ⊢
      exact ⟨outcome.1, outcome.2.1, outcome.2.2.1, outcome.2.2.2.1,
        fun p hs ho => (outcome.2.2.2.2 p ho).trans (outside p hs)⟩
  · simpa only [wire, wi, wl, wv, List.append_assoc] using ref.2.2.2.2

end Quic.TPInt.ARM64
