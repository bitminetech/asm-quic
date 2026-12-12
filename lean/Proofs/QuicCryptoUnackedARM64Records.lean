import Proofs.QuicCryptoUnackedARM64Frames

namespace Quic.CryptoUnacked.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def recordTrace (base : Address) (b : Layout) (j : Nat) (shape : RecordShape) : List Access :=
  [readWidth base 13 (address (b.slot j) flagsOffset) 1, idle base 14] ++
    (match shape with
      | .dead => []
      | .unrelated => [readWidth base 15 (address (b.slot j) spaceOffset) 1, idle base 16, idle base 17]
      | .selected refs =>
        [readWidth base 15 (address (b.slot j) spaceOffset) 1, idle base 16, idle base 17,
          readWidth base 18 (address (b.slot j) frameCountOffset) 1, idle base 19] ++
          framesTrace base b j 0 refs)

theorem inspectRecord {os : OS} {l : Load os.profile} {call : Guest}
    (h : Loaded os l call) {s : Machine} (ready : Ready l.actualEntry (returnPC l) s)
    (pc : s.pc = site l.actualEntry 13) (mem : s.mem = call.machine.mem)
    {j : Nat} {best : UInt64} (r : RingRegs s call.layout j best) (hj : j < call.layout.count) :
    let b := call.layout
    let packet := b.record call.slots j
    ∃ t, Walk l.actualEntry (returnPC l)
        (recordTrace l.actualEntry b j (recordShape b.space packet)) s t ∧
      Ready l.actualEntry (returnPC l) t ∧ t.pc = site l.actualEntry 31 ∧ t.mem = s.mem ∧
      RingRegs t b j (recordMin b.space best packet) ∧ preserved s t := by
  let b := call.layout
  let packet := b.record call.slots j
  let base := l.actualEntry
  let stop := returnPC l
  let flagsAddr := address (b.slot j) flagsOffset
  let flag := call.machine.mem.read8 flagsAddr
  let s1 := put base 14 s 10 (flag.setWidth 64)
  let s2 := advanceTo base (if packet.live then 15 else 31) s1
  have p13 : Walk base stop [readWidth base 13 flagsAddr 1] s s1 := by
    have addr : reg s 9 + 19 = flagsAddr := r.cursor ▸ rfl
    have rd : s.mem.canRead (reg s 9 + 19) 1 = true := by
      rw [addr, mem]
      exact h.readable _ _ (Or.inl (fit_slot h.wellFormed hj (by decide) (by decide)))
    have raw := stepByte (i := 13) (d := 10) (r := 9) (off := 19) (by decide) rfl ready pc rd
    rw [addr, mem] at raw
    exact raw
  have r1 : Ready base stop s1 := ready.put ..
  have r2 : Ready base stop s2 := r1.advanceTo _
  have bit : (reg s1 10).getLsbD 0 = packet.live := by
    simp [s1]
    exact h.layout.live j hj
  have p14 : Walk base stop [idle base 14] s1 s2 := by
    simpa only [bit] using stepTBZ (s := s1) r1 (pc_put ..)
  have abi2 : preserved s s2 := preserved_trans (preserved_put base 14 s 10 _ (by decide))
    (preserved_advanceTo ..)
  have rr2 : RingRegs s2 b j best := by
    constructor <;> simp [s2, s1] <;>
      first | exact r.result | exact r.space | exact r.best | exact r.remaining |
        exact r.start | exact r.finish | exact r.cursor
  cases live : packet.live
  · have out : recordMin b.space best packet = best := by simp [recordMin, live]
    refine ⟨s2, ?_, r2, ?_, rfl, ?_, abi2⟩
    · change Walk base stop (recordTrace base b j (recordShape b.space packet)) s s2
      simpa [recordTrace, recordShape, live, flagsAddr] using p13.append p14
    · simp [s2, live, base]
    · change RingRegs s2 b j (recordMin b.space best packet)
      rw [out]
      exact rr2
  · have pc2 : s2.pc = site base 15 := by simp [s2, live]
    let spaceAddr := address (b.slot j) spaceOffset
    let s3 := put base 16 s2 10 (packet.space.toBitVec.setWidth 64)
    let s4 := flags base 17 s3
      (compareFlags (packet.space.toBitVec.setWidth 64) (b.space.toBitVec.setWidth 64))
    let s5 := advanceTo base (if packet.space = b.space then 18 else 31) s4
    have p15 : Walk base stop [readWidth base 15 spaceAddr 1] s2 s3 := by
      have addr : reg s2 9 + 18 = spaceAddr := rr2.cursor ▸ rfl
      have rd : s2.mem.canRead (reg s2 9 + 18) 1 = true := by
        rw [addr, mem_advanceTo, mem_put, mem]
        exact h.readable _ _ (Or.inl (fit_slot h.wellFormed hj (by decide) (by decide)))
      have raw := stepByte (s := s2) (i := 15) (d := 10) (r := 9) (off := 18)
        (by decide) rfl r2 pc2 rd
      rw [addr] at raw
      have value : s2.mem.read8 spaceAddr = packet.space.toBitVec := by
        rw [mem_advanceTo, mem_put, mem]
        exact h.layout.recordSpace j hj live
      rw [value] at raw
      exact raw
    have r3 : Ready base stop s3 := r2.put ..
    have r4 : Ready base stop s4 := r3.flags ..
    have r5 : Ready base stop s5 := r4.advanceTo _
    have p16 : Walk base stop [idle base 16] s3 s4 := by
      have val : reg s3 10 = packet.space.toBitVec.setWidth 64 := by simp [s3]
      have value : reg s3 4 = b.space.toBitVec.setWidth 64 := by simp [s3]; exact rr2.space
      simpa only [val, value] using stepCmp (s := s3) (i := 16) (a := 10) (b := 4)
        (by decide) rfl r3 (pc_put ..)
    have p17 : Walk base stop [idle base 17] s4 s5 := by
      have cond : (ConditionHolds .NE s4.pstate = true) ↔ packet.space ≠ b.space := by
        change (!(compareFlags (packet.space.toBitVec.setWidth 64) (b.space.toBitVec.setWidth 64)).z) = true ↔ _
        rw [compareZero]
        have small : (packet.space.toBitVec.setWidth 64 : BitVec 64) = b.space.toBitVec.setWidth 64 ↔
            packet.space = b.space := by
          rw [← UInt8.toBitVec_inj]
          let one := packet.space.toBitVec
          let other := b.space.toBitVec
          change (one.setWidth 64 : BitVec 64) = other.setWidth 64 ↔ one = other
          bv_omega
        simp [small]
      have step := stepCond (s := s4) (i := 17) (j := 31) (cc := .NE) (delta := 56)
        (by decide) rfl rfl r4 (pc_flags ..)
      by_cases equal : packet.space = b.space
      · have neg : ¬ ConditionHolds .NE s4.pstate = true := fun yes => cond.mp yes equal
        simpa only [if_neg neg, s5, if_pos equal] using step
      · simpa only [if_pos (cond.mpr equal), s5, if_neg equal] using step
    have rr5 : RingRegs s5 b j best := by
      constructor <;> simp [s5, s4, s3] <;>
        first | exact rr2.result | exact rr2.space | exact rr2.best | exact rr2.remaining |
          exact rr2.start | exact rr2.finish | exact rr2.cursor
    have abi5 : preserved s s5 := preserved_trans abi2
      (preserved_trans (preserved_put base 16 s2 10 _ (by decide))
        (preserved_trans (preserved_flags ..) (preserved_advanceTo ..)))
    have early := p13.append (p14.append (p15.append (p16.append p17)))
    by_cases equal : packet.space = b.space
    · let countAddr := address (b.slot j) frameCountOffset
      let s6 := put base 19 s5 10 (BitVec.ofNat 64 packet.frames.length)
      let s7 := put base 20 s6 11 (framePtr b j 0)
      have pc5 : s5.pc = site base 18 := by simp [s5, equal]
      have p18 : Walk base stop [readWidth base 18 countAddr 1] s5 s6 := by
        have addr : reg s5 9 + 20 = countAddr := rr5.cursor ▸ rfl
        have mem5 : s5.mem = call.machine.mem := mem
        have rd : s5.mem.canRead (reg s5 9 + 20) 1 = true := by
          rw [addr, mem5]
          exact h.readable _ _ (Or.inl (fit_slot h.wellFormed hj (by decide) (by decide)))
        have raw := stepByte (s := s5) (i := 18) (d := 10) (r := 9) (off := 20)
          (by decide) rfl r5 pc5 rd
        rw [addr] at raw
        have value : s5.mem.read8 countAddr = BitVec.ofNat 8 packet.frames.length := by
          rw [mem5]
          exact h.layout.frameCount j hj live equal
        rw [value] at raw
        have lim : packet.frames.length < 2^8 := by
          have bound := h.wellFormed.frameLimit j hj live equal
          change packet.frames.length ≤ 6 at bound
          omega
        have num : (BitVec.ofNat 8 packet.frames.length).setWidth 64 = BitVec.ofNat 64 packet.frames.length := by
          rw [BitVec.toNat_eq]
          simp [Nat.mod_eq_of_lt lim]
        rw [num] at raw
        exact raw
      have p19 : Walk base stop [idle base 19] s6 s7 := by
        have ptr : reg s6 9 + (24#12).zeroExtend 64 = framePtr b j 0 := by
          simp [s6]
          exact rr5.cursor ▸ rfl
        simpa only [ptr] using stepAddImm (s := s6) (i := 19) (d := 11) (r := 9) (n := 24#12)
          (by decide) rfl (r5.put ..) (pc_put ..)
      have fr : FrameRegs s7 b j 0 packet.frames.length best := by
        constructor
        · constructor <;> simp [s7, s6] <;>
            first | exact rr5.result | exact rr5.space | exact rr5.best | exact rr5.remaining |
              exact rr5.start | exact rr5.finish | exact rr5.cursor
        · simp [s7]
        · simp [s7, s6]
      have mem7 : s7.mem = call.machine.mem := mem
      obtain ⟨t, tail, rdy, pct, mt, final, ab⟩ :=
        scanFrames h hj live equal packet.frames List.drop_zero (r5.put .. |>.put ..) (pc_put ..) mem7 fr
      refine ⟨t, ?_, rdy, pct, mt, ?_, preserved_trans abi5
        (preserved_trans (preserved_put base 19 s5 10 _ (by decide))
          (preserved_trans (preserved_put base 20 s6 11 _ (by decide)) ab))⟩
      · change Walk base stop (recordTrace base b j (recordShape b.space packet)) s t
        simpa [recordTrace, recordShape, live, equal, flagsAddr, spaceAddr, countAddr,
          List.append_assoc] using early.append (p18.append (p19.append tail))
      · change RingRegs t b j (recordMin b.space best packet)
        simpa [recordMin, live, equal] using final
    · refine ⟨s5, ?_, r5, ?_, rfl, ?_, abi5⟩
      · change Walk base stop (recordTrace base b j (recordShape b.space packet)) s s5
        simpa [recordTrace, recordShape, live, equal, flagsAddr, spaceAddr] using early
      · simp [s5, equal, base]
      · change RingRegs s5 b j (recordMin b.space best packet)
        simpa [recordMin, live, equal] using rr5

end Quic.CryptoUnacked.ARM64
