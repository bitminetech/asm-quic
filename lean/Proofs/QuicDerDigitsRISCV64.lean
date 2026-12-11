import Proofs.QuicDerDigitsRISCV64Steps
import Proofs.QuicDerDigitsArithmetic
import Proofs.QuicDerDigitsBaseline

set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

noncomputable section
namespace Quic.DerDigits.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

private theorem addressNext (p : Address) (i : Nat) :
    address p i + 1#64 = address p (i+1) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem countWord (s : Guest) :
    mappedBytes s.mapping s.countPointer 8 = BitVec.ofNat 64 s.count := by
  simp [Guest.count]

private def parseWord (n : Nat) (bytes : List UInt8) : Address :=
  encode (parse n bytes)

private structure LoopState (l : Load .linuxRV) (s : Guest) (t : RAMMachine)
    (j n acc : Nat) : Prop where
  frame : ProtectedFrame s.footprint s.machine t
  pc : t.regs.get? .PC = some (address l.actualEntry 8)
  ptr : t.regs.get? .x10 = some (address s.span j)
  left : t.regs.get? .x11 = some (BitVec.ofNat 64 n)
  out : t.regs.get? .x12 = some s.output
  number : t.regs.get? .x13 = some (BitVec.ofNat 64 acc)
  radix : t.regs.get? .x15 = some 10
  limit : t.regs.get? .x16 = some 9

private structure LoopEnd (l : Load .linuxRV) (s : Guest) (t : RAMMachine)
    (value : Address) : Prop where
  frame : ProtectedFrame s.footprint s.machine t
  pc : t.regs.get? .PC = some (address l.actualEntry 36)
  out : t.regs.get? .x12 = some s.output
  number : t.regs.get? .x13 = some value

private theorem prologue {l s} (h : Loaded l s) :
    ∃ t, Executes (readAt l.actualEntry 0 s.countPointer 8 :: controlSites l.actualEntry [2,4,6])
      s.machine t ∧ LoopState l s t 0 s.count 0 ∧ t.mem = s.machine.mem := by
  let a := advance s.machine .x11 (mappedBytes s.mapping s.countPointer 8) (address l.actualEntry 2)
  let b := advance a .x13 0 (address l.actualEntry 4)
  let c := advance b .x15 10 (address l.actualEntry 6)
  let d := advance c .x16 9 (address l.actualEntry 8)
  have fa : ProtectedFrame s.footprint s.machine a := frameAdvance _ _ _ _ _ (by simp [ScratchRegister])
  have fb : ProtectedFrame s.footprint s.machine b :=
    frame_trans fa (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
  have fc : ProtectedFrame s.footprint s.machine c :=
    frame_trans fb (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
  have fd : ProtectedFrame s.footprint s.machine d :=
    frame_trans fc (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
  have ea : Executes [readAt l.actualEntry 0 s.countPointer 8] s.machine a := stepCount h
  have eb : Executes [event l.actualEntry 2] a b :=
    stepAdd h .zero rfl fa (atAdvance _ _ _ _) 0 rfl
  have ec : Executes [event l.actualEntry 4] b c :=
    stepAdd h .radix rfl fb (atAdvance _ _ _ _) 0 rfl
  have ed : Executes [event l.actualEntry 6] c d :=
    stepAdd h .limit rfl fc (atAdvance _ _ _ _) 0 rfl
  refine ⟨d, ea.append (eb.append (ec.append ed)), ⟨fd, atAdvance _ _ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · simpa [d, c, b, a, advance, put, Std.ExtDHashMap.get?_insert, address] using h.atSpan
  · simp [d, c, b, a, advance, put, Std.ExtDHashMap.get?_insert, countWord]
  · simpa [d, c, b, a, advance, put, Std.ExtDHashMap.get?_insert] using h.atOutput
  all_goals simp [d, c, b, a, advance, put, Std.ExtDHashMap.get?_insert]

private theorem loop {l s} (h : Loaded l s) (n j acc : Nat) (t : RAMMachine)
    (remaining : j+n = s.count) (live : LoopState l s t j n acc) :
    ∃ u, Executes (loopTrace l.actualEntry (address s.span j)
      (slice s.mapping.byteAt (address s.span j) n)) t u ∧
      LoopEnd l s u (parseWord acc (slice s.mapping.byteAt (address s.span j) n)) ∧
      u.mem = t.mem := by
  induction n generalizing j acc t with
  | zero =>
    let u := setPCs t (address l.actualEntry 36)
    have step : Executes [event l.actualEntry 8] t u :=
      stepCheckCount h (BitVec.ofNat 64 0) live.frame live.pc live.left
    refine ⟨u, step, ⟨frame_trans live.frame (frameSetPCs _ _ _), atSetPCs _ _, ?_, ?_⟩, rfl⟩
    · simpa [u, setPCs, put, Std.ExtDHashMap.get?_insert] using live.out
    · simpa [u, setPCs, put, Std.ExtDHashMap.get?_insert, slice, parseWord,
        parse, encode] using live.number
  | succ n ih =>
    let p := address s.span j
    let byte := s.mapping.byteAt p
    let digit := digitWord byte
    let a := setPCs t (address l.actualEntry 10)
    let b := advance a .x14 (byte.zeroExtend 64) (address l.actualEntry 14)
    let c := advance b .x14 digit (address l.actualEntry 18)
    have nLt : n+1 < 2^64 := by
      have hcount := (mappedBytes s.mapping s.countPointer 8).isLt
      change s.count < 2^64 at hcount
      omega
    have nonzero : (BitVec.ofNat 64 (n+1) == 0) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro eq
      have := congrArg BitVec.toNat eq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt nLt] at this
    have ea : Executes [event l.actualEntry 8] t a := by
      simpa only [nonzero, Bool.false_eq_true, if_false, a] using
        stepCheckCount h (BitVec.ofNat 64 (n+1)) live.frame live.pc live.left
    have fa : ProtectedFrame s.footprint s.machine a := frame_trans live.frame (frameSetPCs _ _ _)
    have ptr : a.regs.get? .x10 = some p := by
      simpa [a, p, setPCs, put, Std.ExtDHashMap.get?_insert] using live.ptr
    have eb : Executes [readAt l.actualEntry 10 p 1] a b :=
      stepByte h (by omega) fa (atSetPCs _ _) ptr
    have fb : ProtectedFrame s.footprint s.machine b :=
      frame_trans fa (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
    have ec : Executes [event l.actualEntry 14] b c := by
      let staged := put b .nextPC (address l.actualEntry 18)
      have at14 : staged.regs.get? .x14 = some (byte.zeroExtend 64) := by
        simp [staged, b, advance, put, Std.ExtDHashMap.get?_insert]
      have rx : (rX_bits (r 14)).run staged = .ok (byte.zeroExtend 64) staged := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x14 _ at14]
      have result := stepAdd h .subtract rfl fb (atAdvance _ _ _ _) (byte.zeroExtend 64) rx
      have valueEq : byte.zeroExtend 64 + sign_extend (m := 64) (-48 : BitVec 12) = digit := by
        change byte.zeroExtend 64 + (-48 : Address) = byte.zeroExtend 64 - 48
        bv_omega
      rw [valueEq] at result
      exact result
    have fc : ProtectedFrame s.footprint s.machine c :=
      frame_trans fb (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
    have limit : c.regs.get? .x16 = some 9 := by
      simpa [c, b, a, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using live.limit
    have branch := stepCheckDigit h digit fc (atAdvance _ _ _ _) (read_put_other _ .PC .x14 _ (by decide) |>.trans (read_put _ _ _)) limit
    by_cases good : 48 ≤ byte.toNat ∧ byte.toNat ≤ 57
    · let d := setPCs c (address l.actualEntry 22)
      let e := advance d .x13 (BitVec.ofNat 64 acc * 10) (address l.actualEntry 26)
      let f := advance e .x13 (BitVec.ofNat 64 acc * 10 + digit) (address l.actualEntry 28)
      let g := advance f .x10 (address s.span (j+1)) (address l.actualEntry 30)
      let k := advance g .x11 (BitVec.ofNat 64 n) (address l.actualEntry 32)
      let u := setPCs k (address l.actualEntry 8)
      have digitOk : ¬ 9 < digit.toNat := Nat.not_lt_of_ge ((digit_test byte).mpr good)
      have ed : Executes [event l.actualEntry 18] c d := by simpa [d, digitOk] using branch
      have fd : ProtectedFrame s.footprint s.machine d := frame_trans fc (frameSetPCs _ _ _)
      have e13 : d.regs.get? .x13 = some (BitVec.ofNat 64 acc) := by
        simpa [d, c, b, a, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using live.number
      have e15 : d.regs.get? .x15 = some 10 := by
        simpa [d, c, b, a, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using live.radix
      have ee : Executes [event l.actualEntry 22] d e := stepMul h fd (atSetPCs _ _) _ e13 e15
      have fe : ProtectedFrame s.footprint s.machine e :=
        frame_trans fd (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
      have e14 : e.regs.get? .x14 = some digit := by
        simp [e, d, c, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
      have ef : Executes [event l.actualEntry 26] e f :=
        stepAccumulate h fe (atAdvance _ _ _ _) _ _ (by simp [e, advance, put, Std.ExtDHashMap.get?_insert]) e14
      have ff : ProtectedFrame s.footprint s.machine f :=
        frame_trans fe (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
      have p10 : f.regs.get? .x10 = some p := by
        simpa [f, e, d, c, b, a, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using ptr
      have eg : Executes [event l.actualEntry 28] f g := by
        have rx : (rX_bits (r 10)).run (put f .nextPC (address l.actualEntry 30)) =
            .ok p (put f .nextPC (address l.actualEntry 30)) := by
          simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
            run_read _ .x10 _ (inStage f _ _ _ (by decide) p10)]
        have result := stepAdd h .pointer rfl ff (atAdvance _ _ _ _) p rx
        have shifted : p + sign_extend (m := 64) (1 : BitVec 12) = address s.span (j+1) :=
          addressNext _ _
        rw [shifted] at result
        exact result
      have fg : ProtectedFrame s.footprint s.machine g :=
        frame_trans ff (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
      have p11 : g.regs.get? .x11 = some (BitVec.ofNat 64 (n+1)) := by
        simpa [g, f, e, d, c, b, a, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using live.left
      have ek : Executes [event l.actualEntry 30] g k := by
        have rx : (rX_bits (r 11)).run (put g .nextPC (address l.actualEntry 32)) =
            .ok (BitVec.ofNat 64 (n+1)) (put g .nextPC (address l.actualEntry 32)) := by
          simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
            run_read _ .x11 _ (inStage g _ _ _ (by decide) p11)]
        have result := stepAdd h .count rfl fg (atAdvance _ _ _ _) (BitVec.ofNat 64 (n+1)) rx
        have decremented : BitVec.ofNat 64 (n+1) + sign_extend (m := 64) (-1 : BitVec 12) = BitVec.ofNat 64 n := by
          rw [BitVec.ofNat_add]
          change BitVec.ofNat 64 n + 1 + (-1 : Address) = _
          bv_omega
        rw [decremented] at result
        exact result
      have fk : ProtectedFrame s.footprint s.machine k :=
        frame_trans fg (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
      have eu : Executes [event l.actualEntry 32] k u := stepJump h fk (atAdvance _ _ _ _)
      have fu : ProtectedFrame s.footprint s.machine u := frame_trans fk (frameSetPCs _ _ _)
      have newAcc := decimal_step acc byte good.1
      have nxt : LoopState l s u (j+1) n (acc*10 + (byte.toNat - 48)) := by
        refine ⟨fu, atSetPCs _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [u, k, g, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
        · simp [u, k, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
        · simpa [u, k, g, f, e, d, c, b, a, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using live.out
        · have w : BitVec.ofNat 64 acc * 10 + digit = BitVec.ofNat 64 (acc*10 + (byte.toNat - 48)) := newAcc
          have actual : u.regs.get? .x13 = some (BitVec.ofNat 64 acc * 10 + digit) := by
            simp [u, k, g, f, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
          exact actual.trans (congrArg some w)
        · simpa [u, k, g, f, e, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using e15
        · simpa [u, k, g, f, e, d, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using limit
      obtain ⟨v, er, last, mem⟩ := ih (j+1) _ u (by omega) nxt
      have unsigned (v : BitVec 8) : (UInt8.ofNat v.toNat).toNat = v.toNat := by
        simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt v.isLt]
      refine ⟨v, ?_, ?_, mem⟩
      · simpa [slice, loopTrace, controlSites, Quic.DerDigits.sites, p, byte, unsigned, good, p, addressNext s.span j] using
          ea.append (eb.append (ec.append (ed.append (ee.append (ef.append (eg.append (ek.append (eu.append er))))))))
      · simpa [parseWord, slice, parse, encode, p, byte, unsigned, good, p, addressNext s.span j] using last
    · let d := setPCs c (address l.actualEntry 34)
      let e := advance d .x13 (-1) (address l.actualEntry 36)
      have digitBad : 9 < digit.toNat := by
        have test := digit_test byte
        change 9 < (digitWord byte).toNat
        omega
      have ed : Executes [event l.actualEntry 18] c d := by simpa [d, digitBad] using branch
      have fd : ProtectedFrame s.footprint s.machine d := frame_trans fc (frameSetPCs _ _ _)
      have ee : Executes [event l.actualEntry 34] d e := stepAdd h .fail rfl fd (atSetPCs _ _) 0 rfl
      have fe : ProtectedFrame s.footprint s.machine e :=
        frame_trans fd (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
      have unsigned (v : BitVec 8) : (UInt8.ofNat v.toNat).toNat = v.toNat := by
        simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt v.isLt]
      refine ⟨e, ?_, ⟨fe, atAdvance _ _ _ _, ?_, ?_⟩, rfl⟩
      · simpa [slice, loopTrace, p, byte, unsigned, good] using ea.append (eb.append (ec.append (ed.append ee)))
      · simpa [e, d, c, b, a, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using live.out
      · simp [e, advance, put, Std.ExtDHashMap.get?_insert, parseWord, slice,
          parse, encode, p, byte, unsigned, good]


private theorem finish {l s t} (h : Loaded l s) (value : Address) (ready : LoopEnd l s t value) :
    ∃ u, Executes [writeAt l.actualEntry 36 s.output 8, event l.actualEntry 38, event l.actualEntry 40] t u ∧
      ProtectedFrame s.footprint s.machine u ∧ u.regs.get? .PC = some (callReturn l) ∧
      u.regs.get? .x10 = some 0 ∧ u.mem = (patchWord t (s.physicalAt s.output) value).mem := by
  let staged := put t .nextPC (address l.actualEntry 38)
  let a := put (patchWord staged (s.physicalAt s.output) value) .PC (address l.actualEntry 38)
  let b := advance a .x10 0 (address l.actualEntry 40)
  let u := setPCs b (callReturn l)
  have ea : Executes [writeAt l.actualEntry 36 s.output 8] t a :=
    stepStore h value ready.frame ready.pc ready.out ready.number
  have fa : ProtectedFrame s.footprint s.machine a := by
    apply frame_trans ready.frame
    apply frame_trans (frame_put s.footprint t .nextPC (address l.actualEntry 38) (by simp [ScratchRegister]))
    apply frame_trans (frame_patchWord s.footprint staged (s.physicalAt s.output) value h.outputUnprotected)
    exact frame_put _ _ _ _ (by simp [ScratchRegister])
  have eb : Executes [event l.actualEntry 38] a b :=
    stepAdd h .status rfl fa (read_put _ _ _) 0 rfl
  have fb : ProtectedFrame s.footprint s.machine b :=
    frame_trans fa (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
  have eu : Executes [event l.actualEntry 40] b u := stepReturn h fb (atAdvance _ _ _ _)
  have fu : ProtectedFrame s.footprint s.machine u := frame_trans fb (frameSetPCs _ _ _)
  refine ⟨u, ea.append (eb.append eu), fu, atSetPCs _ _, ?_, ?_⟩
  · simp [u, b, setPCs, advance, put, Std.ExtDHashMap.get?_insert]
  · rfl

private theorem inside (p : Address) (extent i : Nat)
    (valid : (region p extent).Valid) (hi : i < extent) :
    (region p extent).Contains (address p i) := by
  change p.toNat + extent ≤ 2^64 at valid
  change p.toNat ≤ (address p i).toNat ∧ (address p i).toNat < p.toNat + extent
  unfold address
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show p.toNat + i < 2^64 by omega), hi]

private theorem bytesLength (read : Address → BitVec 8) (p : Address) (n : Nat) :
    (slice read p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [slice, ih]

private theorem loopBound (base p : Address) (bytes : List UInt8) :
    (loopTrace base p bytes).length ≤ 9 * bytes.length + 1 := by
  induction bytes generalizing p with
  | nil => simp [loopTrace]
  | cons b bs ih =>
    by_cases valid : 48 ≤ b.toNat ∧ b.toNat ≤ 57
    · have step := ih (p + 1#64)
      simp [loopTrace, valid, controlSites, Quic.DerDigits.sites]
      omega
    · simp [loopTrace, valid, controlSites, Quic.DerDigits.sites]
      omega

private def ordinary (base : Address) := sites.map (address base)

private def Safe (p : Public) (e : Access) : Prop :=
  (region p.entry 44).Contains e.pc ∧ AllowsRead .linuxRV p e.read ∧ AllowsWrite p e.write ∧
    e.pc ∈ ordinary p.entry

private theorem safeEvent (p : Public) (g : EntryGeometry .linuxRV p)
    (i : Nat) (hi : i ∈ sites) (r w : Option (Address × Nat))
    (rd : AllowsRead .linuxRV p r) (wr : AllowsWrite p w) :
    Safe p (event p.entry i r w) :=
  ⟨inside p.entry 44 _ g.codeValid (by
      have extent := (fetch_extent i hi).2
      change i + (if _ then 4 else 2) ≤ 44 at extent
      split at extent <;> omega),
    rd, wr, List.mem_map.mpr ⟨i, hi, rfl⟩⟩

private theorem safeSites (p : Public) (g : EntryGeometry .linuxRV p)
    (offsets : List Nat) (known : ∀ n ∈ offsets, n ∈ sites) :
    ∀ e ∈ controlSites p.entry offsets, Safe p e := by
  intro e member
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp member
  exact safeEvent p g n (known n hn) none none trivial trivial

private theorem safeLoop (p : Public) (g : EntryGeometry .linuxRV p)
    (i : Nat) (bytes : List UInt8) (fits : i + bytes.length ≤ p.bytes.length) :
    ∀ e ∈ loopTrace p.entry (address p.span i) bytes, Safe p e := by
  induction bytes generalizing i with
  | nil =>
    intro e member
    simp only [loopTrace, List.mem_singleton] at member
    subst e
    exact safeEvent p g 8 (by decide) none none trivial trivial
  | cons b bs ih =>
    intro e he
    rw [loopTrace] at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (rfl | rfl | rfl | rfl) | rest
    · exact safeEvent p g 8 (by decide) none none trivial trivial
    · apply safeEvent p g 10 (by decide) _ none ?_ trivial
      apply Or.inr
      apply Or.inl
      have h := inside p.span p.bytes.length i g.spanValid (by simp at fits; omega)
      have hi := h.2
      change (address p.span i).toNat < p.span.toNat + p.bytes.length at hi
      exact ⟨h.1, by change (address p.span i).toNat + 1 ≤ p.span.toNat + p.bytes.length; omega⟩
    · exact safeEvent p g 14 (by decide) none none trivial trivial
    · exact safeEvent p g 18 (by decide) none none trivial trivial
    · by_cases good : 48 ≤ b.toNat ∧ b.toNat ≤ 57
      · rw [if_pos good] at rest
        rcases List.mem_append.mp rest with steps | tail
        · apply safeSites p g [22,26,28,30,32] _ e steps
          intro n hn
          simp at hn
          rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide
        · rw [show address p.span i + (1 : Address) = address p.span (i+1) from addressNext _ _] at tail
          exact ih (i+1) (by simp at fits; omega) e tail
      · rw [if_neg good] at rest
        simp only [List.mem_singleton] at rest
        subst e
        exact safeEvent p g 34 (by decide) none none trivial trivial

private theorem invariantTrace (p : Public) (g : EntryGeometry .linuxRV p) :
    ∀ e ∈ trace p, Safe p e := by
  intro e member
  simp only [trace, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at member
  rcases member with ((rfl | prologue) | middle) | (rfl | rfl | rfl)
  · apply safeEvent p g 0 (by decide) _ none ?_ trivial
    exact Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩
  · apply safeSites p g [2,4,6] _ e prologue
    intro n hn
    simp at hn
    rcases hn with rfl | rfl | rfl <;> decide
  · exact safeLoop p g 0 p.bytes (by omega) e (by simpa [address] using middle)
  · exact safeEvent p g 36 (by decide) none _ trivial ⟨Nat.le_refl _, Nat.le_refl _⟩
  · exact safeEvent p g 38 (by decide) none none trivial trivial
  · exact safeEvent p g 40 (by decide) none none trivial trivial

private theorem modelExec {l s} (h : Loaded l s) :
    ∃ t, registered.run l s (trace (key l s)) t ∧
      t.machine.regs.get? .x10 = some 0 ∧
      ProtectedFrame s.footprint s.machine t.machine ∧
      t.machine.mem = (patchWord s.machine (s.physicalAt s.output) (reference (key l s).bytes).2).mem := by
  obtain ⟨start, pre, live, preMem⟩ := prologue h
  obtain ⟨ready, body, done, bodyMem⟩ := loop h s.count 0 0 start (by omega) live
  obtain ⟨endState, suffix, frame, pc, status, mem⟩ :=
    finish h (parseWord 0 (slice s.mapping.byteAt (address s.span 0) s.count)) done
  have result : parseWord 0 (slice s.mapping.byteAt (address s.span 0) s.count) =
      (reference (key l s).bytes).2 := by
    rw [reference_correct]
    simp [parseWord, key, address]
  refine ⟨{s with machine := endState}, ⟨⟨endState, rfl, ?_, pc⟩, ?_⟩, status, frame, ?_⟩
  · simpa [trace, key, address] using pre.append (body.append suffix)
  · intro e member equal
    exact h.returnOutside (equal ▸ (invariantTrace _ h.geometry e member).1)
  · rw [result] at mem
    rw [mem]
    have states : {ready with mem := s.machine.mem} = ready := by
      cases ready
      simp_all
    rw [← states]
    rfl

private theorem storeRead (s t : Guest) (v : Address)
    (same : t.physicalAt = s.physicalAt)
    (mem : t.machine.mem = (patchWord s.machine (s.physicalAt s.output) v).mem)
    (physical : ∀ j < 8, s.physicalAt (address s.output j) = address (s.physicalAt s.output) j) :
    word t s.output = v := by
  have read (j : Nat) (hj : j < 8) :
      before t (address s.output j) = (v >>> (8*j)).setWidth 8 := by
    unfold before
    rw [same, physical j hj, mem]
    exact congrArg (fun o => Option.getD o 0) (patchWord_byte s.machine _ _ j hj)
  let mapping := {t.mapping with byteAt := before t}
  change mappedBytes mapping s.output 8 = _
  have zero : s.output = address s.output 0 := by simp [address]
  conv => lhs; arg 2; rw [zero]
  simp only [mappedBytes, mapping, addressNext]
  rw [read 0 (by decide), read 1 (by decide), read 2 (by decide), read 3 (by decide),
    read 4 (by decide), read 5 (by decide), read 6 (by decide), read 7 (by decide)]
  simp only [BitVec.setWidth_ushiftRight_eq_extractLsb]
  repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  simp

private theorem storeOther (s t : Guest) (v : Address)
    (same : t.physicalAt = s.physicalAt)
    (mem : t.machine.mem = (patchWord s.machine (s.physicalAt s.output) v).mem)
    (apart : ∀ a, ¬ (region s.output 8).Contains a →
      ∀ j < 8, s.physicalAt a ≠ address (s.physicalAt s.output) j) :
    ∀ a, ¬ (region s.output 8).Contains a → before t a = before s a := by
  intro a outside
  unfold before
  rw [same, mem, patchWord_outside]
  intro j hj eq
  exact apart a outside j hj (BitVec.eq_of_toNat_eq eq)

theorem linux_equal : LinuxExpected := by
  have result {l s t events} (h : Loaded l s) (run : registered.run l s events t) :
      t.physicalAt = s.physicalAt ∧ t.machine.regs.get? .x10 = some 0 ∧
      ProtectedFrame s.footprint s.machine t.machine ∧
      t.machine.mem = (patchWord s.machine (s.physicalAt s.output) (reference (key l s).bytes).2).mem ∧
      events = trace (key l s) := by
    obtain ⟨u, known, status, frame, mem⟩ := modelExec h
    obtain ⟨⟨m, rfl, exec, pc⟩, first⟩ := run
    obtain ⟨⟨m', eq, exec', pc'⟩, first'⟩ := known
    obtain ⟨sameTrace, rfl⟩ := exec.unique exec' pc pc' first first'
    subst u
    exact ⟨rfl, status, frame, mem, sameTrace⟩
  apply completed registered
  · intro l s t h run
    have r := (result h run).2.1
    change (t.machine.regs.get? .x10).getD 0 = 0
    rw [r]
    rfl
  · intro l s t h run
    obtain ⟨same, _, frame, mem, _⟩ := result h run
    exact ⟨storeRead s t _ same mem h.physicalOutput,
      storeOther s t _ same mem h.outputNoSynonym, frame⟩
  · intro l s h e member
    obtain ⟨code, read, write, _⟩ := invariantTrace (key l s) h.geometry e member
    exact ⟨code, read, write⟩
  · intro l s t h run
    have frame := (result h run).2.2.1.1
    obtain ⟨⟨m, hm, _, pc⟩, _⟩ := run
    exact ⟨by rw [hm]; exact pc, frame⟩
  · constructor
    · intro l s h
      obtain ⟨t, run, _⟩ := modelExec h
      exact ⟨t, run⟩
    · intro l s h
      have bound := loopBound l.actualEntry s.span (key l s).bytes
      change (trace (key l s)).length ≤ 9*(key l s).bytes.length + 8
      simp only [trace, List.length_append, List.length_cons, List.length_nil]
      change 4 + (loopTrace l.actualEntry s.span (key l s).bytes).length + 3 ≤ _
      omega
  · intro l s t events h run
    exact (result h run).2.2.2.2
  · intro l s h
    apply List.filterMap_eq_nil_iff.mpr
    intro e member
    have pc := (invariantTrace (key l s) h.geometry e member).2.2.2
    exact if_pos (show e.pc ∈ ordinary l.actualEntry from pc)

end Quic.DerDigits.RISCV64
