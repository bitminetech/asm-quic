import Proofs.QuicTPReadRISCV64ByteRound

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

theorem copyWindow {k : ReadKind} (e : Loaded l a) (c : Children RAMMachine)
    (seg : Segment a.b (bytes a s) cur last wire) (nonempty : wire ≠ [])
    (pc : At (a := a) l s (byteOffset k))
    (src : HasWord s 10 cur) (slot : HasWord s 14 (a.b.slot .linuxRV))
    (len : HasWord s 13 (BitVec.ofNat 64 (window wire).length)) (index : HasWord s 15 0) :
    ∃ t, Route engine .linuxRV a.b c
      ((copyLog (byteLog k a.b cur) 0 (window wire).length).map Observation.step) s t ∧
      ByteAt l a k s t cur wire (window wire).length ∧
      At (a := a) l t (byteOffset k + 22) ∧
      Stores (fun v => mappedBytes (mapping a t) v 1) (a.b.slot .linuxRV) (window wire) := by
  have pos : 0 < (window wire).length := by
    rw [copy_size]
    have : wire.length ≠ 0 := by simpa using nonempty
    omega
  have start : ByteAt l a k s s cur wire 0 := by
    refine ⟨?_,src,slot,len,index,fun _ _ => rfl,.start _ _ _ _⟩
    rw [bytePC,if_pos pos]
    exact pc
  obtain ⟨t,path,done⟩ := rounds_run (cpu := engine) (p := .linuxRV) (b := a.b) (c := c)
    (byteLog k a.b cur) (fun i t => ByteAt l a k s t cur wire i) (window wire).length
    (fun _ hi _ h => byteRound e c seg hi h) start
  refine ⟨t,path,done,?_,done.filled.complete ?_⟩
  · simpa [bytePC] using done.pc
  · intro v
    exact readByte a t v

theorem copyCount (k : ReadKind) (b : Buffers) (cur : Address) (wire : Wire) :
    (copyLog (byteLog k b cur) 0 (window wire).length).length =
      min wire.length 8 * 6 := by
  rw [copy_size]
  exact copyLog_length (byteLog k b cur) (k := 6) (fun _ => rfl) _ _

end Quic.TPRead.RISCV64
