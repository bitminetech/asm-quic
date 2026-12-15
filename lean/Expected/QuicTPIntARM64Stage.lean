import Expected.QuicTPIntARM64Copy
import Expected.QuicTPIntARM64WriterMemory

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)

structure StageEntry (base : Word) (stage : Fin 3) (s : State) : Prop where
  call : WriterEntry base stage s
  aligned : s.spAligned = true
  cursorReadable : s.mem.canRead (s.sp + 64) 8 = true
  widthReadable : s.mem.canRead (s.sp + 48) 8 = true
  wireReadable : ∀ i, i < 8 → s.mem.canRead (copyAt (s.sp + 56) i) 1 = true
  destinationWritable : ∀ i, i < 8 → s.mem.canWrite (copyAt (ptr s 0) i) 1 = true
  codeDestination : apart base 400 (ptr s 0) 8
  wireDestination : apart (s.sp + 56) 8 (ptr s 0) 8

def stageWireMemory (out : Word) (mem : Memory) : List UInt8 → Memory
  | [] => mem
  | byte :: tail => stageWireMemory (out + 1) (mem.write8 out byte.toBitVec) tail

def StageExpected : Prop :=
  ∀ (base : Word) (stage : Fin 3) (s : State) (e : StageEntry base stage s),
    ∃ (initial ret t : State) (trace : List Quic.Vput.ARM64.Observation),
      Fetched base s (writerTrace base stage s) initial ∧
      Quic.Vput.ARM64.final (writerBase base) initial = some (ret, trace) ∧
      let wire := Quic.Vput.encode (UInt64.ofBitVec (ptr s 1)) e.call.valueBound
      Fetched base ret (copySetupTrace base stage ret ++
        copyEvents base stage (s.sp + 56) (ptr s 0) wire.length) t ∧
      t.pc = addr base (copyHead stage + 4) ∧ t.status = .Running ∧ t.sp = s.sp ∧
      t.mem = stageWireMemory (ptr s 0) (writerResultMemory s) wire ∧
      ptr t 0 = copyAt (ptr s 0) wire.length ∧
      (∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat < 30 → ptr t i = ptr s i) ∧
      Quic.Vput.ARM64.Entry (writerBase base) initial ∧
      ptr initial 0 = s.sp + 32 ∧ ptr initial 1 = s.sp + 40 ∧ ptr initial 2 = s.sp + 48 ∧
      ptr initial 30 = writerResume base stage ∧ Quic.Vput.ARM64.available initial = 8 ∧
      Quic.Vput.widthClass (Quic.Vput.ARM64.value initial) = wire.length ∧ ret.sp = s.sp

end Quic.TPInt.ARM64
