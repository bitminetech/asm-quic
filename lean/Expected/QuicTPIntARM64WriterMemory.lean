import Expected.QuicTPIntARM64Writer

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)

/-- The writer stores from the least significant byte toward the start of its wire buffer. -/
def writerEncodeStores (m : Memory) (out : Word) : Nat → Word → Memory
  | 0, _ => m
  | n+1, v => writerEncodeStores (m.write8 (Quic.Vput.wireAddress out n) (v.setWidth 8)) out n (v >>> 8)

def writerTagged (value : Word) : Word :=
  value ||| (if Quic.Vput.widthClass value = 1 then 0 else if Quic.Vput.widthClass value = 2 then 0x4000 else
    if Quic.Vput.widthClass value = 4 then 0x80000000 else 0xC000000000000000)

def writerResultMemory (s : State) : Memory :=
  let w := Quic.Vput.widthClass (ptr s 1)
  let out := s.sp + 48
  let m := writeWords s.mem (writerStores s)
  writerEncodeStores (m.write64 out (BitVec.ofNat 64 w)) out w (writerTagged (ptr s 1))

def WriterMemoryExpected : Prop :=
  ∀ base stage s, WriterEntry base stage s →
    ∃ (initial ret : State) (trace : List Quic.Vput.ARM64.Observation),
      Fetched base s (writerTrace base stage s) initial ∧
      Quic.Vput.ARM64.final (writerBase base) initial = some (ret, trace) ∧
      ret.mem = writerResultMemory s ∧ ptr ret 0 = 0 ∧
      ret.pc = writerResume base stage ∧ ret.sp = s.sp ∧ ret.status = .Running

def WriterMemoryReferenceExpected : Prop :=
  ∀ (base : Word) (stage : Fin 3) (s : State) (e : WriterEntry base stage s),
    ∃ (initial ret : State) (trace : List Quic.Vput.ARM64.Observation),
      Fetched base s (writerTrace base stage s) initial ∧
      Quic.Vput.ARM64.final (writerBase base) initial = some (ret, trace) ∧
      let wire := Quic.Vput.encode (UInt64.ofBitVec (ptr s 1)) e.valueBound
      ret.mem = writerResultMemory s ∧ ptr ret 0 = 0 ∧
      ret.pc = writerResume base stage ∧ ret.sp = s.sp ∧ ret.status = .Running ∧
      ret.mem.read64 (s.sp + 48) = BitVec.ofNat 64 wire.length ∧
      (∀ i (h : i < wire.length), ret.mem.read8 (s.sp + 56 + BitVec.ofNat 64 i) = wire[i].toBitVec) ∧
      (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat < 30 → ptr ret i = ptr s i)

end Quic.TPInt.ARM64
