import Proofs.QuicCryptoUnackedARM64Setup

namespace Quic.CryptoUnacked.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def ringStartTrace (base : Address) (b : Layout) : List Access :=
  [ readAt base 7 (address b.conn ringBaseOffset), idle base 8,
    readAt base 9 (address b.conn capacityOffset), idle base 10,
    readAt base 11 (address b.conn headOffset), idle base 12 ]

def ringEnd (b : Layout) : Address := address b.ring (recordSize * b.capacity)

structure RingRegs (s : Machine) (b : Layout) (j : Nat) (best : UInt64) : Prop where
  result : reg s 2 = b.result
  space : reg s 4 = b.space.toBitVec.setWidth 64
  best : reg s 5 = best.toBitVec
  remaining : reg s 6 = BitVec.ofNat 64 (b.count - j)
  start : reg s 7 = b.ring
  finish : reg s 8 = ringEnd b
  cursor : reg s 9 = b.slot j

theorem scale128 (n : Nat) : BitVec.ofNat 64 n <<< (7 : Nat) =
    BitVec.ofNat 64 (recordSize * n) := by
  rw [BitVec.toNat_eq]
  change ((n % 2^64) <<< 7) % 2^64 = (recordSize * n) % 2^64
  simp [Nat.shiftLeft_eq, recordSize, Nat.mul_comm, Nat.mul_mod_mod]

theorem ringSetup {os : OS} {l : Load os.profile} {call : Guest}
    (h : Loaded os l call) {s : Machine} (ready : Ready l.actualEntry (returnPC l) s)
    (pc : s.pc = site l.actualEntry 7) (mem : s.mem = call.machine.mem)
    (r : StartRegs s call.layout call.sent) (nonempty : 0 < call.layout.count) :
    ∃ t, Walk l.actualEntry (returnPC l) (ringStartTrace l.actualEntry call.layout) s t ∧
      Ready l.actualEntry (returnPC l) t ∧ t.pc = site l.actualEntry 13 ∧
      t.mem = s.mem ∧ RingRegs t call.layout 0 call.sent ∧ preserved s t := by
  let b := call.layout
  let base := l.actualEntry
  let stop := returnPC l
  let s1 := put base 8 s 7 (BitVec.ofNat 64 b.ringOffset)
  let s2 := put base 9 s1 7 b.ring
  let s3 := put base 10 s2 8 (BitVec.ofNat 64 b.capacity)
  let s4 := put base 11 s3 8 (ringEnd b)
  let s5 := put base 12 s4 9 (BitVec.ofNat 64 b.head)
  let t := put base 13 s5 9 (b.slot 0)
  have p7 : Walk base stop [readAt base 7 (address b.conn ringBaseOffset)] s s1 := by
    have addr : reg s 3 + 2192 = address b.conn ringBaseOffset := r.conn ▸ rfl
    have rd : s.mem.canRead (reg s 3 + 2192) 8 = true := by
      rw [addr, mem]
      exact h.readable _ _ (Or.inl (fit_conn h.wellFormed (by decide) (by decide)))
    have value : armRead s 3 2192 = BitVec.ofNat 64 b.ringOffset := by
      rw [armRead_codec, addr, mem]
      exact h.layout.ring nonempty
    simpa only [addr, value] using stepLoad (i := 7) (d := 7) (r := 3) (off := 2192)
      (by decide) rfl ready pc rd
  have p8 : Walk base stop [idle base 8] s1 s2 := by
    have addr : reg s1 0 + reg s1 7 = b.ring := by
      simp [s1]
      exact r.state ▸ rfl
    simpa only [addr] using stepAdd (s := s1) (i := 8) (d := 7) (a := 0)
      (b := 7) (by decide) rfl (ready.put ..) (pc_put ..)
  have p9 : Walk base stop [readAt base 9 (address b.conn capacityOffset)] s2 s3 := by
    have addr : reg s2 3 + 2200 = address b.conn capacityOffset := by
      simp [s2, s1]
      exact r.conn ▸ rfl
    have rd : s2.mem.canRead (reg s2 3 + 2200) 8 = true := by
      rw [addr, mem_put, mem_put, mem]
      exact h.readable _ _ (Or.inl (fit_conn h.wellFormed (by decide) (by decide)))
    have value : armRead s2 3 2200 = BitVec.ofNat 64 b.capacity := by
      rw [armRead_codec, addr, mem_put, mem_put, mem]
      exact h.layout.capacity nonempty
    simpa only [addr, value] using stepLoad (s := s2) (i := 9) (d := 8) (r := 3)
      (off := 2200) (by decide) rfl (ready.put .. |>.put ..) (pc_put ..) rd
  have p10 : Walk base stop [idle base 10] s3 s4 := by
    have addr : reg s3 7 + (reg s3 8 <<< (7 : Nat)) = ringEnd b := by
      simp [s3, s2, scale128]
      rfl
    simpa only [addr] using stepScaled (s := s3) (i := 10) (d := 8) (a := 7)
      (b := 8) (by decide) rfl (ready.put .. |>.put .. |>.put ..) (pc_put ..)
  have p11 : Walk base stop [readAt base 11 (address b.conn headOffset)] s4 s5 := by
    have addr : reg s4 3 + 2208 = address b.conn headOffset := by
      simp [s4, s3, s2, s1]
      exact r.conn ▸ rfl
    have mem4 : s4.mem = call.machine.mem := mem
    have rd : s4.mem.canRead (reg s4 3 + 2208) 8 = true := by
      rw [addr, mem4]
      exact h.readable _ _ (Or.inl (fit_conn h.wellFormed (by decide) (by decide)))
    have value : armRead s4 3 2208 = BitVec.ofNat 64 b.head := by
      rw [armRead_codec, addr, mem4]
      exact h.layout.head nonempty
    simpa only [addr, value] using stepLoad (s := s4) (i := 11) (d := 9) (r := 3)
      (off := 2208) (by decide) rfl (ready.put .. |>.put .. |>.put .. |>.put ..) (pc_put ..) rd
  have p12 : Walk base stop [idle base 12] s5 t := by
    have addr : reg s5 7 + (reg s5 9 <<< (7 : Nat)) = b.slot 0 := by
      rw [slot_zero h.wellFormed nonempty]
      simp [s5, s4, s3, s2, scale128]
      rfl
    simpa only [addr] using stepScaled (s := s5) (i := 12) (d := 9) (a := 7)
      (b := 9) (by decide) rfl (ready.put .. |>.put .. |>.put .. |>.put .. |>.put ..) (pc_put ..)
  refine ⟨t, p7.append (p8.append (p9.append (p10.append (p11.append p12)))),
    ⟨ready.loaded, ready.live, ready.apart⟩, rfl, rfl, ?_, ?_⟩
  · constructor <;> simp [t, s5, s4, s3, s2, s1] <;>
      first | exact r.result | exact r.space | exact r.best | exact r.count | rfl
  · apply preserved_trans (preserved_put base 8 s 7 _ (by decide))
    apply preserved_trans (preserved_put base 9 s1 7 _ (by decide))
    apply preserved_trans (preserved_put base 10 s2 8 _ (by decide))
    apply preserved_trans (preserved_put base 11 s3 8 _ (by decide))
    apply preserved_trans (preserved_put base 12 s4 9 _ (by decide))
    exact preserved_put base 13 s5 9 _ (by decide)

end Quic.CryptoUnacked.ARM64
