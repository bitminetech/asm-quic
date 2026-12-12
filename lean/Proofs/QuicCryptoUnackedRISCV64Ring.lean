import Proofs.QuicCryptoUnackedRISCV64Prefix

noncomputable section
namespace Quic.CryptoUnacked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000


def ringEnd (b : Layout) : Baseline.Address := address b.ring (recordSize * b.capacity)

structure RingFixed (s : Guest) (m : RAMMachine) : Prop where
  result : Holds m .x12 s.layout.result
  space : Holds m .x14 (s.layout.space.toBitVec.setWidth 64)
  ring : Holds m .x17 s.layout.ring
  limit : Holds m .x5 (ringEnd s.layout)

theorem RingFixed.update {s : Guest} {b : Baseline.Address} {m t : RAMMachine} {i : Nat}
    {rg : Register} {v : RegisterType rg} (fixed : RingFixed s m) (u : Updated s b m t i rg v)
    (result : Register.x12 ≠ rg) (space : Register.x14 ≠ rg) (ring : Register.x17 ≠ rg)
    (limit : Register.x5 ≠ rg) : RingFixed s t :=
  ⟨u.keep fixed.result (by decide) (by decide) result, u.keep fixed.space (by decide) (by decide) space,
    u.keep fixed.ring (by decide) (by decide) ring, u.keep fixed.limit (by decide) (by decide) limit⟩

theorem RingFixed.transfer {s : Guest} {b : Baseline.Address} {m t : RAMMachine} {i : Nat}
    (fixed : RingFixed s m) (u : Transferred s b m t i) : RingFixed s t :=
  ⟨u.keep fixed.result (by decide) (by decide), u.keep fixed.space (by decide) (by decide),
    u.keep fixed.ring (by decide) (by decide), u.keep fixed.limit (by decide) (by decide)⟩

structure RingRegs (s : Guest) (l : Load .linuxRV) (m : RAMMachine) (i j remaining : Nat)
    (best : UInt64) : Prop where
  frame : Framed s m
  pc : At l.actualEntry m i
  mem : m.mem = s.machine.mem
  fixed : RingFixed s m
  slot : Holds m .x6 (s.layout.slot j)
  count : Holds m .x16 (BitVec.ofNat 64 remaining)
  best : Holds m .x15 best.toBitVec

def ringTrace (base : Baseline.Address) (b : Layout) : List Access :=
  [readAt base 36 4 (address b.conn ringBaseOffset), plain base 40 2,
    readAt base 42 4 (address b.conn capacityOffset), plain base 46 2, plain base 48 2,
    readAt base 50 4 (address b.conn headOffset), plain base 54 2, plain base 56 2]

theorem scale128 (v : Nat) :
    BitVec.ofNat 64 v <<< 7 = BitVec.ofNat 64 (128 * v) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, Nat.mul_comm, BitVec.ofNat_mul]
  rfl

theorem ringStart {l : Load .linuxRV} {s : Guest} (e : Loaded l s) {m : RAMMachine}
    (pre : PrefixRegs s l m) (positive : 0 < s.layout.count) :
    ∃ t, Executes (ringTrace l.actualEntry s.layout) m t ∧
      RingRegs s l t 58 0 s.layout.count s.sent := by
  let b := s.layout
  have at36 : At l.actualEntry m 36 := by simpa [Nat.ne_of_gt positive] using pre.pc
  obtain ⟨a, w36, u36⟩ := load36 e pre.frame at36 pre.mem pre.ringFields (BitVec.add_zero _)
    (.inl (fit_conn e.wellFormed (by decide) (by decide)))
    (data_mod8 _ _ (alignConn e.wellFormed) (by decide))
  have r36 : Holds a .x17 (BitVec.ofNat 64 b.ringOffset) := e.layout.ring positive ▸ u36.value
  obtain ⟨a, w40, u40⟩ := alu40 e u36.frame u36.pc r36
    (u36.keep pre.state (by decide) (by decide) (by decide))
  have ring40 : Holds a .x17 b.ring := by
    simpa only [Layout.ring, address, BitVec.add_comm] using u40.value
  have fields40 := u40.keep (u36.keep pre.ringFields (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  have memory40 := u40.mem.trans (u36.mem.trans pre.mem)
  obtain ⟨a, w42, u42⟩ := load42 e u40.frame u40.pc memory40 fields40
    (address_add b.conn ringBaseOffset 8)
    (.inl (fit_conn e.wellFormed (by decide) (by decide)))
    (data_mod8 _ _ (alignConn e.wellFormed) (by decide))
  have cap42 : Holds a .x5 (BitVec.ofNat 64 b.capacity) := e.layout.capacity positive ▸ u42.value
  obtain ⟨a, w46, u46⟩ := alu46 e u42.frame u42.pc cap42
  have cap46 : Holds a .x5 (BitVec.ofNat 64 (recordSize * b.capacity)) := scale128 _ ▸ u46.value
  have ring46 := u46.keep (u42.keep ring40 (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  obtain ⟨a, w48, u48⟩ := alu48 e u46.frame u46.pc cap46 ring46
  have limit48 : Holds a .x5 (ringEnd b) := by
    simpa only [ringEnd, address, BitVec.add_comm] using u48.value
  have fields48 := u48.keep (u46.keep (u42.keep fields40 (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  have memory48 := u48.mem.trans (u46.mem.trans (u42.mem.trans memory40))
  obtain ⟨a, w50, u50⟩ := load50 e u48.frame u48.pc memory48 fields48
    (address_add b.conn ringBaseOffset 16)
    (.inl (fit_conn e.wellFormed (by decide) (by decide)))
    (data_mod8 _ _ (alignConn e.wellFormed) (by decide))
  have head50 : Holds a .x6 (BitVec.ofNat 64 b.head) := e.layout.head positive ▸ u50.value
  obtain ⟨a, w54, u54⟩ := alu54 e u50.frame u50.pc head50
  have head54 : Holds a .x6 (BitVec.ofNat 64 (recordSize * b.head)) := scale128 _ ▸ u54.value
  have ring54 := u54.keep (u50.keep (u48.keep ring46 (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  obtain ⟨t, w56, u56⟩ := alu56 e u54.frame u54.pc head54 ring54
  have slot : Holds t .x6 (b.slot 0) := by
    rw [slot_zero (l := b) e.wellFormed positive, address, BitVec.add_comm]
    exact u56.value
  have final12 := u56.keep (u54.keep (u50.keep (u48.keep (u46.keep (u42.keep (u40.keep (u36.keep (pre.result) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  have final14 := u56.keep (u54.keep (u50.keep (u48.keep (u46.keep (u42.keep (u40.keep (u36.keep (pre.space) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  have final17 := u56.keep (ring54) (by decide) (by decide) (by decide)
  have final5 := u56.keep (u54.keep (u50.keep (limit48) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  have final16 := u56.keep (u54.keep (u50.keep (u48.keep (u46.keep (u42.keep (u40.keep (u36.keep (pre.count) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  have final15 := u56.keep (u54.keep (u50.keep (u48.keep (u46.keep (u42.keep (u40.keep (u36.keep (pre.best) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)

  refine ⟨t, ?_, u56.frame, u56.pc, u56.mem.trans (u54.mem.trans (u50.mem.trans memory48)),
    ⟨final12, final14, final17, final5⟩, slot, final16, final15⟩
  simpa only [ringTrace, List.singleton_append, List.cons_append, List.nil_append] using
    append w36 (append w40 (append w42 (append w46 (append w48 (append w50 (append w54 w56))))))

end Quic.CryptoUnacked.RISCV64
