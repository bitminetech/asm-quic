import Expected.QuicCloseTimerRISCV64Call
import Proofs.QuicCloseTimerRISCV64Prefix
import Proofs.QuicPTOPeriodUncappedRISCV64Equal

/-! The mapped-word bit lemma follows the checked RISC-V TLS wrapper. -/
noncomputable section
namespace Quic.CloseTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriodUncapped (Event apart extent connectionSize countOffset smoothOffset varianceOffset delayOffset)
open Quic.PTOPeriodUncapped.RISCV64 (relativeAddress)

set_option maxRecDepth 50000
set_option maxHeartbeats 1000000

private theorem mapped_word_bit (m : LinuxMapping) (p : Address) (n byte i : Nat)
    (within : byte < n) (bit : i < 8) :
    (mappedBytes m p n).getLsbD (8 * byte + i) = (m.byteAt (p + BitVec.ofNat 64 byte)).getLsbD i := by
  induction n generalizing p byte with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have first : byte = 0 := by omega
      subst byte
      simp [mappedBytes]
    | succ n =>
      change (mappedBytes m (p + 1#64) (n + 1) ++ m.byteAt p).getLsbD (8 * byte + i) = _
      rw [BitVec.getLsbD_append]
      cases byte with
      | zero => simp [bit]
      | succ byte =>
        have above : ¬8 * (byte + 1) + i < 8 := by omega
        have left : 8 * (byte + 1) + i - 8 = 8 * byte + i := by omega
        simp only [above, if_false, left]
        rw [ih _ _ (by omega), BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, Nat.add_comm 1 byte]


theorem mappedCongr (a b : LinuxMapping) (loc : Word)
    (same : ∀ i < 8, a.byteAt (relativeAddress loc i) = b.byteAt (relativeAddress loc i)) :
    mappedBytes a loc 8 = mappedBytes b loc 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have idx : 8 * (i / 8) + i % 8 = i := by omega
  have byte : i / 8 < 8 := by omega
  have bit : i % 8 < 8 := by omega
  conv => lhs; rw [← idx, mapped_word_bit a loc 8 _ _ byte bit]
  conv => rhs; rw [← idx, mapped_word_bit b loc 8 _ _ byte bit]
  exact congrArg (·.getLsbD (i % 8)) (same _ byte)

theorem mappedMemEq (p : Placement) (s t : RAMMachine) (loc : Word) (same : s.mem = t.mem) :
    mappedBytes (view p s) loc 8 = mappedBytes (view p t) loc 8 := by
  exact mappedCongr _ _ loc (fun j _ => congrArg
    (fun mem : _ => (mem[(p.physical (relativeAddress loc j)).toNat]?).getD 0) same)

theorem mappedWrite (p : Placement) (c : Call) (e : Entry p c) (s : RAMMachine)
    (loc v : Word) (written : loc ∈ writeLocations c) :
    mappedBytes (view p (patchWord s (p.physical loc) v)) loc 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have idx : 8 * (i / 8) + i % 8 = i := by omega
  have byte : i / 8 < 8 := by omega
  have bit : i % 8 < 8 := by omega
  conv => lhs; rw [← idx, mapped_word_bit _ loc 8 _ _ byte bit]
  have value := patchWord_byte s (p.physical loc) v (i / 8) byte
  have addr := e.contiguous loc written (i / 8) byte
  change (((patchWord s (p.physical loc) v).mem[(p.physical (relativeAddress loc (i/8))).toNat]?).getD 0).getLsbD (i%8) = _
  rw [addr]
  unfold relativeAddress
  rw [value]
  simp only [Option.getD_some, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, bit, decide_true,
    Bool.true_and]
  simpa only [Nat.add_comm (i % 8)] using congrArg v.getLsbD idx

theorem mappedWriteOther (p : Placement) (c : Call) (e : Entry p c) (s : RAMMachine)
    (loc other v : Word) (written : loc ∈ writeLocations c)
    (readable : other ∈ writeLocations c) (different : loc ≠ other) :
    mappedBytes (view p (patchWord s (p.physical loc) v)) other 8 = mappedBytes (view p s) other 8 := by
  have sep := e.separateWords loc written other (List.mem_append_left _ readable) different
  apply mappedCongr
  intro i hi
  change ((patchWord s (p.physical loc) v).mem[(p.physical (relativeAddress other i)).toNat]?).getD 0 =
    (s.mem[(p.physical (relativeAddress other i)).toNat]?).getD 0
  rw [e.contiguous other readable i hi]
  unfold relativeAddress
  exact congrArg (·.getD 0) (patchWord_outside s (p.physical loc) v _ (fun j hj eq =>
    sep j hj i hi (BitVec.eq_of_toNat_eq eq.symm)))

theorem mappedInput (p : Placement) (c : Call) (e : Entry p c) (s : RAMMachine)
    (frame : Frame p c s) (loc : Word) (kept : loc ∈ keptInputs c) :
    mappedBytes (view p s) loc 8 = mappedBytes (view p c.initial) loc 8 :=
  mappedCongr _ _ loc (fun i hi => congrArg (·.getD 0) (frame.2 _ (e.keptSeparate loc kept i hi)))

theorem subApart (h : apart a an b bn) (ha : i + m ≤ an) (hb : j + n ≤ bn) :
    apart (relativeAddress a i) m (relativeAddress b j) n := by
  intro k hk l hl
  simp only [relativeAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega) _ (by omega)

theorem apartSymm (h : apart a an b bn) : apart b bn a an :=
  fun i hi j hj => (h j hj i hi).symm

theorem connStackDiff (p : Placement) (c : Call) (e : Entry p c) (off i : Nat)
    (ha : off < connectionSize) (hb : 8 * i < 48) :
    c.conn + BitVec.ofNat 64 off ≠ slot c i := e.connStack off ha (8 * i) hb

theorem slotDiff (c : Call) (a b : Nat) (ha : a < 5) (hb : b < 5) (neq : a ≠ b) :
    slot c a ≠ slot c b := by
  intro eq
  have cancel : BitVec.ofNat 64 (8 * a) = BitVec.ofNat 64 (8 * b) :=
    (BitVec.add_right_inj (frameBase c)).mp eq
  have h := congrArg BitVec.toNat cancel
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem preparedSpace (p : Placement) (c : Call) (e : Entry p c) :
    mappedBytes (view p (prefixMemory p c)) (slot c 3) 8 = 2 := by
  let saved := patchWord (patchWord (patchWord c.initial (p.physical (slot c 0)) c.returnPC)
    (p.physical (slot c 1)) c.conn) (p.physical (slot c 2)) c.clock
  let setSpace := patchWord saved (p.physical (slot c 3)) 2
  have away : c.conn + countOffset ≠ slot c 3 := connStackDiff p c e 2296 3 (by decide) (by decide)
  exact (mappedWriteOther p c e setSpace (c.conn + countOffset) (slot c 3) 0 (countLoc c)
    (stackLoc c 3 (by decide)) away).trans
    (mappedWrite p c e saved (slot c 3) 2 (stackLoc c 3 (by decide)))

private theorem preparedCount (p : Placement) (c : Call) (e : Entry p c) :
    mappedBytes (view p (prefixMemory p c)) (c.conn + countOffset) 8 = 0 := by
  let saved := patchWord (patchWord (patchWord c.initial (p.physical (slot c 0)) c.returnPC)
    (p.physical (slot c 1)) c.conn) (p.physical (slot c 2)) c.clock
  let setSpace := patchWord saved (p.physical (slot c 3)) 2
  exact mappedWrite p c e setSpace (c.conn + countOffset) 0 (countLoc c)

private structure Prepared (p : Placement) (c : Call) (s : RAMMachine) : Prop where
  mem : s.mem = (prefixMemory p c).mem
  frame : Frame p c s
  pc : s.regs.get? .PC = some (ptoBase c)
  ra : s.regs.get? .x1 = some (continuation c)
  sp : s.regs.get? .x2 = some (frameBase c)
  conn : s.regs.get? .x10 = some c.conn
  space : s.regs.get? .x11 = some (slot c 3)
  out : s.regs.get? .x12 = some (slot c 4)

private theorem ptoNat (p : Placement) (c : Call) (e : Entry p c) :
    (ptoBase c).toNat = c.base.toNat - 336 :=
  BitVec.toNat_sub_of_le (x := c.base) (y := 336#64) e.ptoLow

private theorem leafAligned (p : Placement) (c : Call) (e : Entry p c)
    (i : Nat) (hi : i ∈ Quic.PTOPeriodUncapped.RISCV64.allOffsets) :
    Sail.BitVec.access (relativeAddress (ptoBase c) i) 0 = 0#1 := by
  have checked : ∀ j ∈ Quic.PTOPeriodUncapped.RISCV64.allOffsets, j < 100 ∧ j % 2 = 0 := by decide
  obtain ⟨bound, even⟩ := checked i hi
  have fits := e.ptoLow
  have algn := e.codeAlign
  apply halfword_aligned_of_toNat
  simp only [relativeAddress, BitVec.toNat_add, BitVec.toNat_ofNat, ptoNat p c e]
  omega

private theorem slotExtent (p : Placement) (c : Call) (e : Entry p c) (i : Nat) (bound : i < 5) :
    extent (slot c i) 8 := by
  refine ⟨slotAlign p c e i, ?_⟩
  have h := stackNat p c e
  have low := e.stackLow
  have high := c.stack.isLt
  simp only [slot, relativeAddress, BitVec.toNat_add, BitVec.toNat_ofNat, h]
  omega

private theorem connReadLoc (c : Call) (offset : Word)
    (h : offset ∈ [varianceOffset, smoothOffset, delayOffset, countOffset]) :
    c.conn + offset ∈ writeLocations c ++ keptInputs c := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact List.mem_append_right _ (by simp [keptInputs])
  · exact List.mem_append_right _ (by simp [keptInputs])
  · exact List.mem_append_right _ (by simp [keptInputs])
  · exact List.mem_append_left _ (countLoc c)

private theorem connSlotApart (p : Placement) (c : Call) (e : Entry p c) (i : Nat) (bound : i < 5) :
    apart c.conn connectionSize (slot c i) 8 := by
  simpa only [relativeAddress, BitVec.add_zero] using subApart e.connStack (i := 0) (j := 8 * i)
    (m := connectionSize) (n := 8) (by omega) (by omega)

private theorem stackSlotsApart (c : Call) :
    apart (slot c 3) 8 (slot c 4) 8 := by
  intro i hi j hj h
  have q : BitVec.ofNat 64 (24 + i) = BitVec.ofNat 64 (32 + j) := by
    apply (BitVec.add_right_inj (frameBase c)).mp
    simpa only [slot, relativeAddress, BitVec.ofNat_add, ← BitVec.add_assoc] using h
  have bad := congrArg BitVec.toNat q
  simp only [BitVec.toNat_ofNat] at bad
  omega

private def leafContext (p : Placement) (c : Call) (s : RAMMachine) (e : Entry p c)
    (ram : LeafRAM p c) (pre : Prepared p c s) : PTOContext := by
  let storeGrant := e.platform.store s pre.frame (slot c 4) (stackLoc c 4 (by decide))
  have connGrant (off : Word) (h : off ∈ [varianceOffset, smoothOffset, delayOffset, countOffset]) :=
    e.platform.read s pre.frame (c.conn + off) (connReadLoc c off h)
  have spaceGrant := e.platform.read s pre.frame (slot c 3)
    (List.mem_append_left _ (stackLoc c 3 (by decide)))
  exact {
    p := ⟨s, ptoBase c, c.conn, slot c 3, slot c 4, frameBase c, continuation c⟩
    map := view p s
    footprint := ram.footprint
    scope := ram.scope
    platform := ram.stableRead s pre.frame
    pc := pre.pc
    conn := pre.conn
    space := pre.space
    output := pre.out
    sp := pre.sp
    ra := pre.ra
    stack := by
      rw [stackNat p c e]
      have a := e.stackAlign
      have b := e.stackLow
      omega
    target := by
      apply halfword_aligned_of_toNat
      have a := e.codeAlign
      simp only [continuation, relativeAddress, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    misa := (pre.frame.1 .misa (by simp [maintained])).trans ram.misa
    supervisor := (pre.frame.1 .senvcfg (by simp [maintained])).trans ram.senvcfg
    machine := (pre.frame.1 .menvcfg (by simp [maintained])).trans ram.menvcfg
    privilege := storeGrant.user
    mstatus := storeGrant.mstatus
    mode := storeGrant.translationMode
    stateExtent := e.connExtent
    spaceExtent := slotExtent p c e 3 (by decide)
    outputExtent := slotExtent p c e 4 (by decide)
    codeExtent := by
      change (ptoBase c).toNat + 100 ≤ 2^64
      rw [ptoNat p c e]
      have f := c.base.isLt
      have h := e.ptoLow
      omega
    separateCode := apartSymm e.ptoConn
    separateSpace := connSlotApart p c e 3 (by decide)
    separateOutput := connSlotApart p c e 4 (by decide)
    codeAligned := fun i hi => leafAligned p c e i (by
      simp only [Quic.PTOPeriodUncapped.RISCV64.offsets, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> decide)
    codeScope := fun i hi => ram.fetchScope i (by
      simp only [Quic.PTOPeriodUncapped.RISCV64.offsets, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> decide)
    code := fun i hi => ram.fetch s pre.frame i (by
      simp only [Quic.PTOPeriodUncapped.RISCV64.offsets, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> decide)
    readScope := ram.packetSpace
    readable := spaceGrant.1
    unmasked := spaceGrant.2
    allAligned := leafAligned p c e
    allScope := ram.fetchScope
    allCode := ram.fetch s pre.frame
    connScope := ram.connection
    connReadable := fun off h => (connGrant off h).1
    connUnmasked := fun off h => (connGrant off h).2 }

private def leafOutput (p : Placement) (c : Call) (s : RAMMachine) (e : Entry p c)
    (ram : LeafRAM p c) (pre : Prepared p c s) :
    Quic.PTOPeriodUncapped.RISCV64.OutputRAM (leafContext p c s e ram pre) where
  physical := p.physical (slot c 4)
  platform := ram.stableWrite s pre.frame
  writable := e.platform.store s pre.frame (slot c 4) (stackLoc c 4 (by decide))
  separated := ram.protect
  separateSpace := stackSlotsApart c
  separateCode := by
    change apart (ptoBase c) Quic.PTOPeriodUncapped.RISCV64.bytes.length (slot c 4) 8
    simpa only [relativeAddress, BitVec.add_zero] using subApart e.ptoStack (i := 0) (j := 32)
      (m := Quic.PTOPeriodUncapped.RISCV64.bytes.length) (n := 8) (by omega) (by decide)

private theorem leafInputs (p : Placement) (c : Call) (s : RAMMachine) (e : Entry p c)
    (ram : LeafRAM p c) (pre : Prepared p c s) :
    Quic.PTOPeriodUncapped.RISCV64.inputs (leafContext p c s e ram pre).toContext = ptoInputs p c := by
  have space := (mappedMemEq p s (prefixMemory p c) (slot c 3) pre.mem).trans (preparedSpace p c e)
  have smooth := mappedInput p c e s pre.frame (c.conn + smoothOffset) (by simp [keptInputs])
  have variance := mappedInput p c e s pre.frame (c.conn + varianceOffset) (by simp [keptInputs])
  have delay := mappedInput p c e s pre.frame (c.conn + delayOffset) (by simp [keptInputs])
  have count := (mappedMemEq p s (prefixMemory p c) (c.conn + countOffset) pre.mem).trans (preparedCount p c e)
  have pack (a b c d e f g h i j : Word)
      (ha : a = f) (hb : b = g) (hc : c = h) (hd : d = i) (he : e = j) :
      Quic.PTOPeriodUncapped.PublicWords.mk a b c d e = Quic.PTOPeriodUncapped.PublicWords.mk f g h i j := by
    rw [ha, hb, hc, hd, he]
  exact pack _ _ _ _ _ _ _ _ _ _ space smooth variance delay count

theorem through_call_ready :
  ∀ p c, Entry p c → LeafRAM p c →
    ∃ (ctx : PTOContext) (resumed : RAMMachine) (trace : List Event),
      Fetched c.base c.initial (prefixTrace c) ctx.p.entry ∧
      Quic.PTOPeriodUncapped.RISCV64.FetchedFull (ptoBase c) ctx.p.entry
        (Quic.PTOPeriodUncapped.RISCV64.fullTrace ctx) resumed ∧
      ctx.p.base = ptoBase c ∧ ctx.p.target = continuation c ∧
      Quic.PTOPeriodUncapped.RISCV64.inputs ctx.toContext = ptoInputs p c ∧
      trace = prefixTrace c ++ Quic.PTOPeriodUncapped.RISCV64.fullTrace ctx ∧ trace.length ≤ 41 ∧
      resumed.regs.get? .PC = some (continuation c) ∧ resumed.regs.get? .x2 = some (frameBase c) ∧
      resumed.regs.get? .x10 = some (Quic.PTOPeriodUncapped.result (ptoInputs p c)).1 ∧
      resumed.mem = (throughCallMemory p c).mem ∧ Frame p c resumed ∧
      ctx.p.conn = c.conn ∧ ctx.p.spacePtr = slot c 3 ∧ ctx.p.outPtr = slot c 4 ∧
      Nonempty (Quic.PTOPeriodUncapped.RISCV64.OutputRAM ctx) := by
  intro p c e ram
  obtain ⟨s, front, mem, frame, pc, ra, sp, conn, space, out⟩ := prefix_equal p c e
  let pre : Prepared p c s := ⟨mem, frame, pc, ra, sp, conn, space, out⟩
  let leaf := leafContext p c s e ram pre
  let destination := leafOutput p c s e ram pre
  obtain ⟨resumed, retired, reference, normal, count⟩ := Quic.PTOPeriodUncapped.RISCV64.equal leaf destination
  obtain ⟨next, status, keep⟩ := normal
  have words := leafInputs p c s e ram pre
  have returnedMem : resumed.mem = (throughCallMemory p c).mem := by
    refine reference.trans ?_
    unfold Quic.PTOPeriodUncapped.RISCV64.storeReference throughCallMemory postPeriod
    rw [words]
    cases (Quic.PTOPeriodUncapped.result (ptoInputs p c)).2 with
    | none => exact mem
    | some period => exact wordMem s (prefixMemory p c) (p.physical (slot c 4)) period mem
  have effects : Quic.PTOPeriodUncapped.RISCV64.storeReference leaf destination =
      (match postPeriod p c with | some period => patchWord s (p.physical (slot c 4)) period | none => s).mem := by
    unfold Quic.PTOPeriodUncapped.RISCV64.storeReference postPeriod
    rw [words]
    cases (Quic.PTOPeriodUncapped.result (ptoInputs p c)).2 <;> rfl
  have resumeFrame : Frame p c resumed := by
    refine ⟨?_, ?_, ?_⟩
    · intro reg holds
      have subset : Quic.PTOPeriodUncapped.RISCV64.Preserved reg := by
        unfold maintained at holds
        exact ⟨holds.1, holds.2.1, holds.2.2.2.2.2.2.1, holds.2.2.2.2.2.2.2.1,
          holds.2.2.2.2.2.2.2.2.2.1, holds.2.2.2.2.2.2.2.2.2.2.1,
          holds.2.2.2.2.2.2.2.2.2.2.2.1, holds.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      exact (keep reg subset).trans (frame.1 reg holds)
    · intro i outside
      rw [reference, effects]
      cases postPeriod p c with
      | none => exact frame.2 i outside
      | some period =>
        exact (frameWord e frame (slot c 4) period (stackLoc c 4 (by decide))).2 i outside
    · intro i present
      rw [reference, effects]
      cases postPeriod p c with
      | none => exact frame.retains i present
      | some period =>
        exact (frameWord e frame (slot c 4) period (stackLoc c 4 (by decide))).retains i present
  refine ⟨leaf, resumed, _, front, retired, rfl, rfl, words, rfl, ?_, next, ?_, ?_, returnedMem, resumeFrame, rfl, rfl, rfl, ⟨destination⟩⟩
  · rw [List.length_append]
    change 11 + (Quic.PTOPeriodUncapped.RISCV64.fullTrace leaf).length ≤ 41
    omega
  · exact (keep .x2 (by unfold Quic.PTOPeriodUncapped.RISCV64.Preserved; decide)).trans sp
  · have inputEq : Quic.PTOPeriodUncapped.RISCV64.inputs leaf.toContext = ptoInputs p c := words
    exact status.trans (congrArg (fun input => some (Quic.PTOPeriodUncapped.result input).1) inputEq)

theorem through_call_equal : ThroughCallExpected := by
  intro p c e ram
  obtain ⟨ctx, resumed, trace, a, b, d, f, g, h, i, j, k, l, m, n, _⟩ :=
    through_call_ready p c e ram
  exact ⟨ctx, resumed, trace, a, b, d, f, g, h, i, j, k, l, m, n⟩

#print axioms Quic.CloseTimer.RISCV64.through_call_equal

end Quic.CloseTimer.RISCV64
