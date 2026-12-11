import Expected.QuicTPIntARM64Prefix
import Requirements.QuicVputARM64

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)

def writerBase (base : Word) : Word := base - 0x4720

def writerSetup (stage : Fin 3) : Nat := 17 + 19 * stage.val

def writerResume (base : Word) (stage : Fin 3) : Word := addr base (writerSetup stage + 8)

def writerStores (s : State) : List (Word × Word) :=
  [(s.sp + 32, ptr s 1), (s.sp + 40, 8), (s.sp + 64, ptr s 0)]

structure WriterEntry (base : Word) (stage : Fin 3) (s : State) : Prop where
  image : HasImage base s.mem
  writerImage : Quic.Vput.ARM64.HasImage (writerBase base) s.mem
  pc : s.pc = addr base (writerSetup stage)
  live : s.status = .Running
  stackAligned : s.sp.toNat % 16 = 0
  stackExtent : s.sp.toNat + 80 ≤ 2 ^ 64
  codeStack : apart base 400 s.sp 80
  writerStack : apart (writerBase base) 128 s.sp 80
  inputReadable : s.mem.canRead (s.sp + 32) 8 = true
  capacityReadable : s.mem.canRead (s.sp + 40) 8 = true
  inputWritable : s.mem.canWrite (s.sp + 32) 8 = true
  capacityWritable : s.mem.canWrite (s.sp + 40) 8 = true
  cursorWritable : s.mem.canWrite (s.sp + 64) 8 = true
  resultWritable : s.mem.canWrite (s.sp + 48) 16 = true
  valueBound : (ptr s 1).toNat < 2 ^ 62
  writerExtent : (writerBase base).toNat + 128 ≤ 2 ^ 64

def writerTrace (base : Word) (stage : Fin 3) (s : State) : List Observation :=
  let start := writerSetup stage
  [⟨addr base start, [], [(s.sp + 32, 8)]⟩, ⟨addr base (start + 1), [], []⟩,
   ⟨addr base (start + 2), [], [(s.sp + 40, 8)]⟩, ⟨addr base (start + 3), [], [(s.sp + 64, 8)]⟩,
   ⟨addr base (start + 4), [], []⟩, ⟨addr base (start + 5), [], []⟩,
   ⟨addr base (start + 6), [], []⟩, ⟨addr base (start + 7), [], []⟩]

def WriterExpected : Prop :=
  ∀ base stage s, WriterEntry base stage s →
    ∃ t, Fetched base s (writerTrace base stage s) t ∧
      Quic.Vput.ARM64.Entry (writerBase base) t ∧
      t.mem = writeWords s.mem (writerStores s) ∧ t.sp = s.sp ∧
      ptr t 0 = s.sp + 32 ∧ ptr t 1 = s.sp + 40 ∧ ptr t 2 = s.sp + 48 ∧
      ptr t 30 = writerResume base stage ∧
      Quic.Vput.ARM64.value t = ptr s 1 ∧ Quic.Vput.ARM64.available t = 8 ∧
      (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat < 30 → ptr t i = ptr s i)

def ThroughWriterExpected : Prop :=
  ∀ (base : Word) (stage : Fin 3) (s : State) (entry : WriterEntry base stage s),
    ∃ (initial ret : State) (trace : List Quic.Vput.ARM64.Observation),
      Fetched base s (writerTrace base stage s) initial ∧
      Quic.Vput.ARM64.final (writerBase base) initial = some (ret, trace) ∧
      let wire := Quic.Vput.encode (UInt64.ofBitVec (ptr s 1)) entry.valueBound
      ptr ret 0 = 0 ∧ ret.pc = writerResume base stage ∧ ret.sp = s.sp ∧ ret.status = .Running ∧
      ret.mem.read64 (s.sp + 48) = BitVec.ofNat 64 wire.length ∧
      (∀ i (h : i < wire.length), ret.mem.read8 (s.sp + 56 + BitVec.ofNat 64 i) = wire[i].toBitVec) ∧
      (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat < 30 → ptr ret i = ptr s i)

end Quic.TPInt.ARM64
