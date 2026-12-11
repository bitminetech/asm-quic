import Expected.QuicTPIntRISCV64Copy

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def fullByteData (v : CopyMaterial) : ByteLoopData :=
  ⟨v.pointers.dst,v.pointers.src,v.wire,v.physical⟩

def CopyWordsRepresent (v : CopyMaterial) : Prop :=
  ∀ i < copyWords v, ∀ b : Nat, b < 8 →
    ((v.words i >>> (8 * b)).setWidth 8) = v.wire[8 * i + b]!

def CopyBytesExpected : Prop :=
  ∀ s base stage v, CopyEntry s base stage v → CopyWordsRepresent v →
    let t := copyDone s base stage v
    t.mem = (byteLoopImage s (fullByteData v) v.wire.length).mem ∧
    ((∀ i j, i < v.wire.length → j < v.wire.length → v.physical i = v.physical j → i = j) →
      ∀ i (hi : i < v.wire.length), t.mem[(v.physical i).toNat]? = some v.wire[i])

end Quic.TPInt.RISCV64
