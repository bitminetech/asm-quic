import Expected.QuicTPReadRISCV64Machine
import Proofs.QuicTPReadClaim
import Proofs.QuicTPReadRISCV64Complete

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 800000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}



private theorem toCode {p : Profile} {b : Buffers} {target resume : Address}
    (c : ComparisonImage p b target resume) : CIDCode p b target resume :=
  ⟨c.primary,c.tail,c.separate,c.primaryAway,c.tailAway,c.outside⟩

theorem Admitted.decode (e : Admitted l a) : DecoderGrant a := by
  have z := e.decoder
  refine ⟨z.apart,z.padded,z.separate,z.contiguous,?_⟩
  intro k s f
  obtain ⟨scope,status,mode,h,read⟩ := z.available (callOffset k + 4)
    (by cases k <;> decide) s f.platform
  refine ⟨⟨scope,status,mode⟩,?_,read⟩
  exact ⟨h.platform,h.wordRAM,h.codeScope,h.baseAligned,
    h.targetAligned,h.codeRegion,h.physicalRegion,h.outputUnprotected,
    h.misa,h.supervisor,h.machine,h.privilege,
    h.statusReg,h.mp,h.modeGrant,h.unmaskedInput,
    h.unmaskedCapacity,h.readInput,h.readCapacity,h.writeWidth,
    h.writeValue,h.fetchAt⟩

theorem Admitted.compare (e : Admitted l a) : CIDGrant a := by
  have h := e.comparison
  have site (k : Identity) : (k.offset,cidOffset k+4) ∈ comparisons := by cases k <;> decide
  have eq (k : Identity) : comparisonArgs a.b (k.offset,cidOffset k+4) = nativeArgs a.b k := rfl
  refine ⟨fun k => toCode (h.code _ (site k)),fun s f => h.image s f.platform,
    fun s f => h.tail s f.platform,?_,fun s f => h.words s f.platform,?_⟩
  · intro s f k
    rw [← eq k]
    exact h.stable s f.platform _ (site k)
  · intro s f k
    rw [← eq k]
    exact h.tailRAM s f.platform _ (site k)

theorem Admitted.copy (e : Admitted l a) : CopyGrant a := by
  refine ⟨e.token.code,?_⟩
  intro s cur last wire q h aligned src
  have count := (mappedWord (a := a) (s := s) (e.loaded.geometry.frameFit (d := 160) (by decide)) rfl).trans h.count
  exact e.token.access s cur h.frame.platform h.pc h.returning h.sp h.dst h.src h.arg count aligned src

end Quic.TPRead.RISCV64
