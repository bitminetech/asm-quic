import Proofs.QuicCryptoUnackedARM64Ring

namespace Quic.CryptoUnacked.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def framePtr (b : Layout) (j i : Nat) : Address :=
  address (b.slot j) (frameOffset i)

structure FrameRegs (s : Machine) (b : Layout) (j i n : Nat) (best : UInt64) : Prop where
  ring : RingRegs s b j best
  ptr : reg s 11 = framePtr b j i
  remaining : reg s 10 = BitVec.ofNat 64 n

def frameTrace (base : Address) (b : Layout) (j i : Nat) (crypto : Bool) : List Access :=
  [idle base 20, readWidth base 21 (framePtr b j i) 1, idle base 22, idle base 23] ++
    (if crypto then [readAt base 24 (address (b.slot j) (packedOffset i)),
      idle base 25, idle base 26, idle base 27] else []) ++
    [idle base 28, idle base 29, idle base 30]

theorem takeMin (best candidate : UInt64) :
    (if ¬best.toBitVec ≤ candidate.toBitVec then candidate.toBitVec else best.toBitVec) =
      (min best candidate).toBitVec := by
  change _ = (if best ≤ candidate then best else candidate).toBitVec
  by_cases h : best ≤ candidate
  · have hex : best.toBitVec ≤ candidate.toBitVec := h
    simp [h, hex]
  · have hex : ¬best.toBitVec ≤ candidate.toBitVec := h
    simp [h, hex]

theorem cryptoPart {os : OS} {l : Load os.profile} {call : Guest}
    (h : Loaded os l call) {s : Machine} (ready : Ready l.actualEntry (returnPC l) s)
    (pc : s.pc = site l.actualEntry 24) (mem : s.mem = call.machine.mem)
    {j i n : Nat} {best : UInt64}
    (r : FrameRegs s call.layout j i n best)
    (hj : j < call.layout.count) (live : (call.layout.record call.slots j).live = true)
    (same : (call.layout.record call.slots j).space = call.layout.space)
    (hi : i < (call.layout.record call.slots j).frames.length)
    (crypto : ((call.layout.record call.slots j).frames[i]).kind = 1) :
    let b := call.layout
    let f := (b.record call.slots j).frames[i]
    ∃ t, Walk l.actualEntry (returnPC l)
        [readAt l.actualEntry 24 (address (b.slot j) (packedOffset i)),
          idle l.actualEntry 25, idle l.actualEntry 26, idle l.actualEntry 27] s t ∧
      Ready l.actualEntry (returnPC l) t ∧ t.pc = site l.actualEntry 28 ∧ t.mem = s.mem ∧
      FrameRegs t b j i n (frameMin best f) ∧ preserved s t := by
  let b := call.layout
  let f := (b.record call.slots j).frames[i]
  let base := l.actualEntry
  let stop := returnPC l
  let s1 := put base 25 s 12 f.offsetAndLength.toBitVec
  let s2 := put base 26 s1 12 f.offset.toBitVec
  let s3 := flags base 27 s2 (compareFlags f.offset.toBitVec best.toBitVec)
  let t := put base 28 s3 5 (frameMin best f).toBitVec
  have addr : reg s 11 + 8 = address (b.slot j) (packedOffset i) := by
    rw [r.ptr]
    change address (address (b.slot j) (frameOffset i)) 8 = _
    rw [address_add]
    congr 1
    simp [frameOffset, packedOffset]
    omega
  have bound := h.wellFormed.frameLimit j hj live same
  have p24 : Walk base stop [readAt base 24 (address (b.slot j) (packedOffset i))] s s1 := by
    have rd : s.mem.canRead (reg s 11 + 8) 8 = true := by
      rw [addr, mem]
      apply h.readable _ _ (Or.inl (fit_slot h.wellFormed hj (by decide) _))
      change 32 + 16 * i + 8 ≤ 128
      omega
    have val : armRead s 11 8 = f.offsetAndLength.toBitVec := by
      rw [armRead_codec, addr, mem]
      exact h.layout.packed j hj live same i hi crypto
    simpa only [addr, val] using stepLoad (i := 24) (d := 12) (r := 11)
      (off := 8) (by decide) rfl ready pc rd
  have ready1 : Ready base stop s1 := ready.put ..
  have ready2 : Ready base stop s2 := ready1.put ..
  have ready3 : Ready base stop s3 := ready2.flags ..
  have p25 : Walk base stop [idle base 25] s1 s2 := by
    have eq : reg s1 12 &&& 0xffffffffffff = f.offset.toBitVec := by
      simp [s1]
      exact packed_mask f.offsetAndLength
    simpa only [eq] using stepMask (s := s1) ready1 (pc_put ..)
  have p26 : Walk base stop [idle base 26] s2 s3 := by
    have a : reg s2 12 = f.offset.toBitVec := by simp [s2]
    have c : reg s2 5 = best.toBitVec := by simp [s2, s1]; exact r.ring.best
    simpa only [a, c] using stepCmp (s := s2) (i := 26) (a := 12) (b := 5)
      (by decide) rfl ready2 (pc_put ..)
  have p27 : Walk base stop [idle base 27] s3 t := by
    have a : reg s3 12 = f.offset.toBitVec := by simp [s3, s2]
    have c : reg s3 5 = best.toBitVec := by simp [s3, s2, s1]; exact r.ring.best
    have cond : ConditionHolds .CC s3.pstate = !decide (best.toBitVec ≤ f.offset.toBitVec) := by
      change (!(compareFlags f.offset.toBitVec best.toBitVec).c) = _
      rw [compareCarry]
    have value : (if ConditionHolds .CC s3.pstate then reg s3 12 else reg s3 5) =
        (frameMin best f).toBitVec := by
      rw [a, c, cond, frameMin]
      have hf : (f.kind == 1) = true := beq_iff_eq.mpr crypto
      simp only [hf, if_true, Bool.not_eq_true', decide_eq_false_iff_not]
      exact takeMin best f.offset
    simpa only [value] using stepSelect (s := s3) (i := 27) (d := 5) (a := 12) (b := 5)
      (cc := .CC) (by decide) rfl ready3 (pc_flags ..)
  refine ⟨t, p24.append (p25.append (p26.append p27)), ready3.put .., rfl, rfl, ?_, ?_⟩
  · constructor
    · constructor <;> simp [t, s3, s2, s1] <;>
        first | exact r.ring.result | exact r.ring.space | exact r.ring.remaining |
          exact r.ring.start | exact r.ring.finish | exact r.ring.cursor | rfl
    · simp [t, s3, s2, s1]; exact r.ptr
    · simp [t, s3, s2, s1]; exact r.remaining
  · apply preserved_trans (preserved_put base 25 s 12 _ (by decide))
    apply preserved_trans (preserved_put base 26 s1 12 _ (by decide))
    apply preserved_trans (preserved_flags base 27 s2 _)
    exact preserved_put base 28 s3 5 _ (by decide)

theorem advanceFrame {base stop : Address} {s : Machine} (ready : Ready base stop s)
    (pc : s.pc = site base 28) {b : Layout} {j i n : Nat} {best : UInt64}
    (r : FrameRegs s b j i (n+1) best) :
    ∃ t, Walk base stop [idle base 28, idle base 29, idle base 30] s t ∧
      Ready base stop t ∧ t.pc = site base 20 ∧ t.mem = s.mem ∧
      FrameRegs t b j (i+1) n best ∧ preserved s t := by
  let s1 := put base 29 s 11 (framePtr b j (i+1))
  let s2 := put base 30 s1 10 (BitVec.ofNat 64 n)
  let t := advanceTo base 20 s2
  have stepPtr : reg s 11 + (16#12).zeroExtend 64 = framePtr b j (i+1) := by
    rw [r.ptr]
    change address (framePtr b j i) 16 = _
    simp [framePtr, address_add, frameOffset, Nat.mul_succ, Nat.add_assoc]
  have p28 : Walk base stop [idle base 28] s s1 := by
    simpa only [stepPtr] using stepAddImm (i := 28) (d := 11) (r := 11)
      (n := 16#12) (by decide) rfl ready pc
  have stepCount : reg s1 10 - 1 = BitVec.ofNat 64 n := by
    change reg s 10 - 1#64 = _
    rw [r.remaining, BitVec.ofNat_add]
    bv_omega
  have p29 : Walk base stop [idle base 29] s1 s2 := by
    simpa only [stepCount] using stepSubImm (s := s1) (i := 29) (d := 10) (r := 10)
      (by decide) rfl (ready.put ..) (pc_put ..)
  have p30 : Walk base stop [idle base 30] s2 t :=
    stepBranch (s := s2) (i := 30) (j := 20) (delta := -40) (by decide) rfl rfl
      (ready.put .. |>.put ..) (pc_put ..)
  refine ⟨t, p28.append (p29.append p30), ⟨ready.loaded, ready.live, ready.apart⟩,
    rfl, rfl, ?_, ?_⟩
  · constructor
    · constructor <;> simp [t, s2, s1] <;>
        first | exact r.ring.result | exact r.ring.space | exact r.ring.best |
          exact r.ring.remaining | exact r.ring.start | exact r.ring.finish | exact r.ring.cursor
    · simp [t, s2, s1]
    · simp [t, s2]
  · exact preserved_trans (preserved_put base 29 s 11 _ (by decide))
      (preserved_trans (preserved_put base 30 s1 10 _ (by decide)) (preserved_advanceTo ..))

theorem frameStep {os : OS} {l : Load os.profile} {call : Guest}
    (h : Loaded os l call) {s : Machine} (ready : Ready l.actualEntry (returnPC l) s)
    (pc : s.pc = site l.actualEntry 20) (mem : s.mem = call.machine.mem)
    {j i n : Nat} {best : UInt64} (r : FrameRegs s call.layout j i (n+1) best)
    (hj : j < call.layout.count) (live : (call.layout.record call.slots j).live = true)
    (same : (call.layout.record call.slots j).space = call.layout.space)
    (hi : i < (call.layout.record call.slots j).frames.length) (hn : n < 6) :
    let b := call.layout
    let f := (b.record call.slots j).frames[i]
    ∃ t, Walk l.actualEntry (returnPC l) (frameTrace l.actualEntry b j i (f.kind == 1)) s t ∧
      Ready l.actualEntry (returnPC l) t ∧ t.pc = site l.actualEntry 20 ∧ t.mem = s.mem ∧
      FrameRegs t b j (i+1) n (frameMin best f) ∧ preserved s t := by
  let b := call.layout
  let f := (b.record call.slots j).frames[i]
  let base := l.actualEntry
  let stop := returnPC l
  let s1 := advanceTo base 21 s
  let s2 := put base 22 s1 12 (f.kind.toBitVec.setWidth 64)
  let s3 := flags base 23 s2 (kindFlags (f.kind.toBitVec.setWidth 64))
  let s4 := advanceTo base (if f.kind = 1 then 24 else 28) s3
  have p20 : Walk base stop [idle base 20] s s1 := by
    have nz : reg s 10 ≠ 0 := by
      rw [r.remaining]
      intro hz
      have hzNat := congrArg BitVec.toNat hz
      simp [Nat.mod_eq_of_lt (by omega : n + 1 < 2^64)] at hzNat
    simpa only [if_neg nz] using stepCBZ (i := 20) (j := 31) (r := 10)
      (delta := 44) (by decide) rfl rfl ready pc
  have r1 : Ready base stop s1 := ready.advanceTo _
  have limit := h.wellFormed.frameLimit j hj live same
  have p21 : Walk base stop [readWidth base 21 (framePtr b j i) 1] s1 s2 := by
    have addr : reg s1 11 + 0 = framePtr b j i := by simp [s1]; exact r.ptr
    have rd : s1.mem.canRead (reg s1 11 + 0) 1 = true := by
      rw [addr, mem_advanceTo, mem]
      apply h.readable _ _ (Or.inl (fit_slot h.wellFormed hj (by decide) _))
      change 24 + 16 * i + 1 ≤ 128
      omega
    have value : s1.mem.read8 (reg s1 11 + 0) = f.kind.toBitVec := by
      rw [addr, mem_advanceTo, mem]
      exact h.layout.kind j hj live same i hi
    have step := stepByte (s := s1) (i := 21) (d := 12) (r := 11)
      (off := 0) (by decide) rfl r1 (pc_advanceTo ..) rd
    rw [addr] at step
    have value' : s1.mem.read8 (framePtr b j i) = f.kind.toBitVec := addr ▸ value
    rw [value'] at step
    exact step
  have r2 : Ready base stop s2 := r1.put ..
  have r3 : Ready base stop s3 := r2.flags ..
  have p22 : Walk base stop [idle base 22] s2 s3 := by
    have val : reg s2 12 = f.kind.toBitVec.setWidth 64 := by simp [s2]
    simpa only [val] using stepKind (s := s2) r2 (pc_put ..)
  have p23 : Walk base stop [idle base 23] s3 s4 := by
    have test : (ConditionHolds .NE s3.pstate = true) ↔ f.kind ≠ 1 := by
      change (!(kindFlags (f.kind.toBitVec.setWidth 64)).z) = true ↔ _
      rw [kindZero]
      simp [← UInt8.toBitVec_inj, UInt8.toBitVec_ofNat]
    have after := stepCond (s := s3) (i := 23) (j := 28) (cc := .NE)
      (delta := 20) (by decide) rfl rfl r3 (pc_flags ..)
    by_cases crypto : f.kind = 1
    · have falseTest : ¬ ConditionHolds .NE s3.pstate = true := fun yes => test.mp yes crypto
      simpa only [if_neg falseTest, s4, if_pos crypto] using after
    · simpa only [if_pos (test.mpr crypto), s4, if_neg crypto] using after
  have fixed : FrameRegs s4 b j i (n+1) best := by
    constructor
    · constructor <;> simp [s4, s3, s2, s1] <;>
        first | exact r.ring.result | exact r.ring.space | exact r.ring.best |
          exact r.ring.remaining | exact r.ring.start | exact r.ring.finish | exact r.ring.cursor
    · simp [s4, s3, s2, s1]; exact r.ptr
    · simp [s4, s3, s2, s1]; exact r.remaining
  have live4 : Ready base stop s4 := r3.advanceTo _
  have preserved4 : preserved s s4 :=
    preserved_trans (preserved_advanceTo ..)
      (preserved_trans (preserved_put base 22 s1 12 _ (by decide))
        (preserved_trans (preserved_flags ..) (preserved_advanceTo ..)))
  have early :=  p20.append (p21.append (p22.append p23))
  by_cases crypto : f.kind = 1
  · have pc4 : s4.pc = site base 24 := by simp [s4, crypto]
    obtain ⟨s5, mid, r5, pc5, mem5, rr5, abi5⟩ :=
      cryptoPart h live4 pc4 mem fixed hj live same hi crypto
    obtain ⟨t, tail, rt, pct, mt, rr, abi⟩ := advanceFrame r5 pc5 rr5
    refine ⟨t, ?_, rt, pct, mt.trans mem5, rr, preserved_trans preserved4 (preserved_trans abi5 abi)⟩
    have c : (f.kind == 1) = true := beq_iff_eq.mpr crypto
    change Walk base stop (frameTrace base b j i (f.kind == 1)) s t
    simpa only [frameTrace, c, if_true, List.append_assoc, List.cons_append, List.nil_append]
      using early.append (mid.append tail)
  · have pc4 : s4.pc = site base 28 := by simp [s4, crypto]
    have fmin : frameMin best f = best := by simp [frameMin, crypto]
    obtain ⟨t, tail, rt, pct, mt, rr, abi⟩ := advanceFrame live4 pc4 fixed
    refine ⟨t, ?_, rt, pct, mt, ?_, preserved_trans preserved4 abi⟩
    · have c : (f.kind == 1) = false := beq_eq_false_iff_ne.mpr crypto
      change Walk base stop (frameTrace base b j i (f.kind == 1)) s t
      simpa only [frameTrace, c, Bool.false_eq_true, if_false,
        List.append_assoc, List.cons_append, List.nil_append] using early.append tail
    · change FrameRegs t b j (i+1) n (frameMin best f)
      rw [fmin]
      exact rr

def framesTrace (base : Address) (b : Layout) (j : Nat) :
    Nat → List Bool → List Access
  | _, [] => [idle base 20]
  | i, crypto :: rest => frameTrace base b j i crypto ++ framesTrace base b j (i+1) rest

theorem scanFrames {os : OS} {l : Load os.profile} {call : Guest}
    (h : Loaded os l call) {j : Nat} (hj : j < call.layout.count)
    (live : (call.layout.record call.slots j).live = true)
    (same : (call.layout.record call.slots j).space = call.layout.space)
    (rest : List Frame) {i : Nat} (atIndex : (call.layout.record call.slots j).frames.drop i = rest)
    {s : Machine} (ready : Ready l.actualEntry (returnPC l) s)
    (pc : s.pc = site l.actualEntry 20) (mem : s.mem = call.machine.mem)
    {best : UInt64} (r : FrameRegs s call.layout j i rest.length best) :
    ∃ t, Walk l.actualEntry (returnPC l)
        (framesTrace l.actualEntry call.layout j i (rest.map fun f => f.kind == 1)) s t ∧
      Ready l.actualEntry (returnPC l) t ∧ t.pc = site l.actualEntry 31 ∧ t.mem = s.mem ∧
      RingRegs t call.layout j (rest.foldl frameMin best) ∧ preserved s t := by
  induction rest generalizing i s best with
  | nil =>
    have zero : reg s 10 = 0 := r.remaining
    let t := advanceTo l.actualEntry 31 s
    have walk : Walk l.actualEntry (returnPC l) [idle l.actualEntry 20] s t := by
      simpa only [zero, if_pos rfl] using stepCBZ (i := 20) (j := 31) (r := 10)
        (delta := 44) (by decide) rfl rfl ready pc
    refine ⟨t, walk, ready.advanceTo _, rfl, rfl, ?_, preserved_advanceTo ..⟩
    constructor <;> simp [t] <;>
      first | exact r.ring.result | exact r.ring.space | exact r.ring.best |
        exact r.ring.remaining | exact r.ring.start | exact r.ring.finish | exact r.ring.cursor
  | cons fr frames ih =>
    have hi : i < (call.layout.record call.slots j).frames.length := by
      have len := congrArg List.length atIndex
      simp at len
      omega
    have facts := atIndex
    rw [List.drop_eq_getElem_cons hi] at facts
    obtain ⟨rfl, drop⟩ := List.cons.inj facts
    have hn : frames.length < 6 := by
      have len := congrArg List.length atIndex
      have limit := h.wellFormed.frameLimit j hj live same
      simp at len
      omega
    obtain ⟨m, first, rdy, at20, mem1, rr, ab⟩ := frameStep h ready pc mem r hj live same hi hn
    obtain ⟨t, tail, resultReady, donePC, mem2, final, abi⟩ :=
      ih drop rdy at20 (mem1.trans mem) rr
    exact ⟨t, first.append tail, resultReady, donePC, mem2.trans mem1, final, preserved_trans ab abi⟩

end Quic.CryptoUnacked.ARM64
