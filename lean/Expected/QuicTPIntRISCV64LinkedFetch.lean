import Expected.QuicTPIntRISCV64Fetch
import Expected.QuicTPIntLinked

namespace Quic.TPInt.RISCV64

open Linked (Word)

def linkedAddress (base : Word) (offset : Nat) : Word := base + BitVec.ofNat 64 offset

def linkedChunk (base : Word) (a : Word) (n : Nat) : List (BitVec 8) :=
  (bytes.drop (a-base).toNat).take n

def LinkedFetchExpected : Prop :=
  let profile := Linked.Profile.linuxRV
  let image := Linked.sites profile
  let base := image.entry
  PartitionExpected ∧ DecodeExpected ∧ FetchExpected ∧
  image.nested.map Linked.Edge.site = [0x02c,0x042,0x08c,0x0d6].map (linkedAddress base) ∧
  image.nested.map Linked.Edge.resume = [0x030,0x046,0x090,0x0da].map (linkedAddress base) ∧
  image.nested.map Linked.Edge.dest = [image.widthEntry,image.writerEntry,image.writerEntry,image.writerEntry] ∧
  image.nested.map (fun e => linkedChunk base e.site e.bytes.length) =
    image.nested.map (fun e => e.bytes.map UInt8.toBitVec) ∧
  image.nested.map (fun e => linkedChunk base e.resume e.resumeBytes.length) =
    image.nested.map (fun e => e.resumeBytes.map UInt8.toBitVec) ∧
  image.incoming.length = 6 ∧ image.incoming.map Linked.Edge.dest = List.replicate 6 base ∧
  ∀ e ∈ image.incoming ++ image.nested, Linked.edgeMatches profile e

end Quic.TPInt.RISCV64
