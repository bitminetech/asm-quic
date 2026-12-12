import Proofs.QuicCryptoUnackedRISCV64Access

noncomputable section
namespace Quic.CryptoUnacked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000


theorem alignConn {b : Layout} {slots : Nat → Record} (w : WellFormed b slots) :
    b.conn.toNat % 8 = 0 := data_mod8 _ _ w.stateAligned w.connectionAligned

theorem alignSent {b : Layout} {slots : Nat → Record} (w : WellFormed b slots) :
    b.sent.toNat % 8 = 0 := by
  apply data_mod8 _ _ (alignConn w)
  unfold sentOffset
  omega

theorem countBound {b : Layout} {slots : Nat → Record} (w : WellFormed b slots) :
    b.count < 2^64 := by have := w.countInRange; have := w.capacityLimit; omega

theorem zeroCount {b : Layout} {slots : Nat → Record} (w : WellFormed b slots) :
    (BitVec.ofNat 64 b.count == 0) = decide (b.count = 0) := by
  by_cases nz : b.count = 0
  · simp [nz]
  · have bit : BitVec.ofNat 64 b.count ≠ 0 := by
      intro h
      have eq := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (countBound w)] at eq
      exact nz eq
    simpa [nz] using bit

def prefixTrace (base : Baseline.Address) (b : Layout) : List Access :=
  [readAt base 0 2 b.request, readAt base 2 2 (address b.request 8),
    plain base 4 2, plain base 6 4, plain base 10 4, plain base 14 2,
    readAt base 16 4 b.sent, plain base 20 2, plain base 22 4, plain base 26 2,
    readAt base 28 4 (address b.conn countOffset), plain base 32 4]

structure PrefixRegs (s : Guest) (l : Load .linuxRV) (m : RAMMachine) : Prop where
  frame : Framed s m
  pc : At l.actualEntry m (if s.layout.count = 0 then 142 else 36)
  mem : m.mem = s.machine.mem
  state : Holds m .x10 s.layout.state
  result : Holds m .x12 s.layout.result
  ringFields : Holds m .x13 (address s.layout.conn ringBaseOffset)
  space : Holds m .x14 (s.layout.space.toBitVec.setWidth 64)
  best : Holds m .x15 s.sent.toBitVec
  count : Holds m .x16 (BitVec.ofNat 64 s.layout.count)

theorem runPrefix {l : Load .linuxRV} {s : Guest} (e : Loaded l s) :
    ∃ t, Executes (prefixTrace l.actualEntry s.layout) s.machine t ∧ PrefixRegs s l t := by
  let b := s.layout
  have at0 : At l.actualEntry s.machine 0 := by
    simpa only [At, address_zero] using e.atPC
  have fit0 : fits b.requestRegion b.request 8 := by
    simpa only [address_zero] using fit_request e.wellFormed (off := 0) (width := 8)
      (by decide) (by decide)
  obtain ⟨m0, w0, u0⟩ := load0 e (frame_refl _ _) at0 rfl e.argRequest
    (BitVec.add_zero _) (.inr fit0) e.wellFormed.requestAligned
  have reg0 : Holds m0 .x13 (BitVec.ofNat 64 b.connOffset) := e.layout.connection ▸ u0.value
  have req0 := u0.keep e.argRequest (by decide) (by decide) (by decide)
  obtain ⟨m2, w2, u2⟩ := load2 e u0.frame u0.pc u0.mem req0 rfl
    (.inr (fit_request e.wellFormed (by decide) (by decide)))
    (data_mod8 _ _ e.wellFormed.requestAligned (by decide))
  have reg2 : Holds m2 .x14 (b.space.toBitVec.setWidth 64) := e.layout.space ▸ u2.value
  have state2 := u2.keep (u0.keep e.argState (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  obtain ⟨m4, w4, u4⟩ := alu4 e u2.frame u2.pc (u2.keep reg0 (by decide) (by decide) (by decide)) state2
  have reg4 : Holds m4 .x13 b.conn := by
    simpa only [Layout.conn, address, BitVec.add_comm] using u4.value
  obtain ⟨m6, w6, u6⟩ := alu6 e u4.frame u4.pc
  have space6 := u6.keep (u4.keep reg2 (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  obtain ⟨m10, w10, u10⟩ := alu10 e u6.frame u6.pc space6 u6.value
  have conn10 := u10.keep (u6.keep reg4 (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  obtain ⟨m14, w14, u14⟩ := alu14 e u10.frame u10.pc u10.value conn10
  have memory14 := u14.mem.trans (u10.mem.trans (u6.mem.trans (u4.mem.trans (u2.mem.trans u0.mem))))
  have sentAddr : b.space.toBitVec.setWidth 64 * 496 + b.conn + 728 = b.sent := by
    unfold Layout.sent sentOffset address
    have width : b.space.toBitVec.setWidth 64 = BitVec.ofNat 64 b.space.toNat := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, UInt8.toNat_toBitVec, BitVec.toNat_ofNat]
    rw [width, Nat.add_comm, Nat.mul_comm, BitVec.ofNat_add, BitVec.ofNat_mul]
    bv_omega
  obtain ⟨m16, w16, u16⟩ := load16 e u14.frame u14.pc memory14 u14.value sentAddr
    (.inl (fit_sent e.wellFormed)) (alignSent e.wellFormed)
  have sent16 : Holds m16 .x15 s.sent.toBitVec := e.layout.sent ▸ u16.value
  obtain ⟨m20, w20, u20⟩ := alu20 e u16.frame u16.pc
  obtain ⟨m22, w22, u22⟩ := alu22 e u20.frame u20.pc u20.value
  have conn22 := u22.keep (u20.keep (u16.keep (u14.keep conn10 (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  obtain ⟨m26, w26, u26⟩ := alu26 e u22.frame u22.pc conn22 u22.value
  have ring26 : Holds m26 .x13 (address b.conn ringBaseOffset) := u26.value
  have addr28 : address b.conn ringBaseOffset + 24 = address b.conn countOffset :=
    address_add b.conn ringBaseOffset 24
  have memory26 := u26.mem.trans (u22.mem.trans (u20.mem.trans (u16.mem.trans memory14)))
  obtain ⟨m28, w28, u28⟩ := load28 e u26.frame u26.pc memory26 ring26 addr28
    (.inl (fit_conn e.wellFormed (by decide) (by decide)))
    (data_mod8 _ _ (alignConn e.wellFormed) (by decide))
  have n28 : Holds m28 .x16 (BitVec.ofNat 64 b.count) := e.layout.count ▸ u28.value
  have target : (if branchCond (BitVec.ofNat 64 b.count) 0 .BEQ then 142 else 36) =
      (if b.count = 0 then 142 else 36) := by
    change (if (BitVec.ofNat 64 s.layout.count == 0) then 142 else 36) = _
    rw [zeroCount e.wellFormed]
    simp [b]
  obtain ⟨t, w32, u32⟩ := branch32 e u28.frame u28.pc n28 _ target
  have final10 := u32.keep (u28.keep (u26.keep (u22.keep (u20.keep (u16.keep (u14.keep (u10.keep (u6.keep (u4.keep (u2.keep (u0.keep (e.argState) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)
  have final12 := u32.keep (u28.keep (u26.keep (u22.keep (u20.keep (u16.keep (u14.keep (u10.keep (u6.keep (u4.keep (u2.keep (u0.keep (e.argResult) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)
  have final13 := u32.keep (u28.keep (ring26) (by decide) (by decide) (by decide)) (by decide) (by decide)
  have final14 := u32.keep (u28.keep (u26.keep (u22.keep (u20.keep (u16.keep (u14.keep (u10.keep (u6.keep (u4.keep (reg2) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)
  have final15 := u32.keep (u28.keep (u26.keep (u22.keep (u20.keep (sent16) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)
  have final16 := u32.keep (n28) (by decide) (by decide)

  refine ⟨t, ?_, u32.frame, u32.pc, u32.mem.trans (u28.mem.trans memory26),
    final10, final12, final13, final14, final15, final16⟩
  simpa only [prefixTrace, List.singleton_append, List.cons_append, List.nil_append] using
    append w0 (append w2 (append w4 (append w6 (append w10 (append w14
      (append w16 (append w20 (append w22 (append w26 (append w28 w32))))))))))

end Quic.CryptoUnacked.RISCV64
