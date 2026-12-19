import Proofs.QuicTPReadARM64ByteRound

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

theorem copyWindow {k : ReadKind} (e : Loaded l a) (c : Children Arm64.State)
    (seg : Segment a.b (bytes s.mem) cur last wire) (nonempty : wire ≠ [])
    (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (byteOffset k))
    (sp : s.sp = a.b.fp os.profile)
    (src : reg s 0 = cur) (slot : reg s 4 = a.b.slot os.profile)
    (len : reg s 3 = BitVec.ofNat 64 (window wire).length) (index : reg s 5 = 0) :
    ∃ t, Route engine os.profile a.b c
      ((copyLog (byteLog k os.profile a.b cur) 0 (window wire).length).map Observation.step) s t ∧
      ByteAt a k s t cur wire (window wire).length ∧
      t.pc = a.b.entry + BitVec.ofNat 64 (byteOffset k + 20) ∧
      Stores t.mem.read8 (a.b.slot os.profile) (window wire) := by
  have pos : 0 < (window wire).length := by
    rw [copy_size]
    have : wire.length ≠ 0 := by simpa using nonempty
    omega
  have start : ByteAt a k s s cur wire 0 := by
    refine ⟨f,live,?_,sp,src,slot,len,index,fun _ _ _ => rfl,rfl,.start _ _ _ _⟩
    rw [bytePC,if_pos pos]
    exact pc
  obtain ⟨t,path,done⟩ := rounds_run (cpu := engine) (p := os.profile) (b := a.b) (c := c)
    (byteLog k os.profile a.b cur) (fun i t => ByteAt a k s t cur wire i) (window wire).length
    (fun _ hi _ h => byteRound e c seg hi h) start
  refine ⟨t,path,done,?_,done.filled.complete ?_⟩
  · simpa [bytePC] using done.pc
  · intro v
    have atV : bytes t.mem v.toNat = UInt8.ofBitVec (t.mem.read8 v) :=
      Quic.StreamAdvance.ARM64.bytes_address t.mem v
    rw [atV]

theorem copyCount (k : ReadKind) (b : Buffers) (p : Profile) (cur : Address) (wire : Wire) :
    (copyLog (byteLog k p b cur) 0 (window wire).length).length =
      min wire.length 8 * 5 := by
  rw [copy_size]
  exact copyLog_length (byteLog k p b cur) (k := 5) (fun _ => rfl) _ _

end Quic.TPRead.ARM64
