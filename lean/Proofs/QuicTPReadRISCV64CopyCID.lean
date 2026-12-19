import Proofs.QuicTPReadRISCV64CIDByteRound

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
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

theorem copyCID {k : Identity} (e : Loaded l a) (c : Children RAMMachine)
    (seg : Segment a.b (bytes a s) cur last wire) (nonempty : wire ≠ []) (small : wire.length ≤ 20)
    (pc : At (a := a) l s (cidByteOffset k))
    (src : HasWord s 5 cur) (slot : HasWord s 6 (a.b.slot .linuxRV))
    (finish : HasWord s 24 (relativeAddress cur wire.length)) :
    ∃ t, Route engine .linuxRV a.b c
      ((copyLog (cidByteLog k a.b cur) 0 wire.length).map Observation.step) s t ∧
      CIDByteAt l a k s t cur wire wire.length ∧
      At (a := a) l t (cidByteOffset k + 16) ∧
      Stores (fun v => mappedBytes (mapping a t) v 1) (a.b.slot .linuxRV) wire := by
  have pos : 0 < wire.length := by
    have : wire.length ≠ 0 := by simpa using nonempty
    omega
  have start : CIDByteAt l a k s s cur wire 0 := by
    refine ⟨?_,?_,?_,finish,fun _ _ => rfl,.start _ _ _ _ small⟩
    · rw [cidBytePC,if_pos pos];exact pc
    · simpa [relativeAddress] using src
    · simpa [relativeAddress] using slot
  obtain ⟨t,path,done⟩ := rounds_run (cpu := engine) (p := .linuxRV) (b := a.b) (c := c)
    (cidByteLog k a.b cur) (fun i t => CIDByteAt l a k s t cur wire i) wire.length
    (fun _ hi _ h => cidByteRound e c seg hi h) start
  refine ⟨t,path,done,?_,done.filled.complete ?_⟩
  · simpa [cidBytePC] using done.pc
  · intro v
    exact readByte a t v

theorem cidCopyCount (k : Identity) (b : Buffers) (cur : Address) (wire : Wire) :
    (copyLog (cidByteLog k b cur) 0 wire.length).length =
      wire.length * 5 := by
  exact copyLog_length (cidByteLog k b cur) (k := 5) (fun _ => rfl) _ _

end Quic.TPRead.RISCV64
