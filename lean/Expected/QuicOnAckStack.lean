import Expected.QuicOnAckContract
import Expected.QuicStreamFreeNested

namespace Quic.OnAck.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (subvalid)
variable {p : Profile} {b : Buffers}

namespace Geometry

variable (g : Geometry p b)
include g

theorem stack : (b.stack p).Valid := g.valid _ (by simp [Buffers.regions,Buffers.exclusive])
theorem state : b.state.Valid := g.valid _ (by simp [Buffers.regions,Buffers.exclusive])

omit g in
theorem scratchStack (p : Profile) (b : Buffers) : inside (b.stack p) (b.stackBase p) (writable p) := by
  simp only [inside, Buffers.stack]
  omega

theorem scratch : (b.scratch p).Valid := subvalid g.stack (scratchStack p b)

theorem connection_nat : b.connection.toNat = b.arena.toNat + b.conn := by
  have := g.conn
  have valid := g.state
  simp only [Region.Valid,Buffers.state] at valid
  rw [Buffers.connection,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem stack_nat : (b.stackBase p).toNat = b.sp.toNat - writable p := by
  have := g.below
  have := BitVec.isLt b.sp
  unfold Buffers.stackBase
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem fp_nat : (b.fp p).toNat = b.sp.toNat - frame p := by
  have h := g.below
  unfold writable at h
  unfold Buffers.fp
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem nested_sp : (b.fp p - BitVec.ofNat 64 p.stack).toNat =
    (b.fp p).toNat - p.stack := by
  have bound := g.below
  have eq := g.fp_nat
  unfold writable depth at bound
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,BitVec.toNat_ofNat]; omega),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

end Geometry

end Quic.OnAck.Registered
