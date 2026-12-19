import Proofs.QuicTPReadX86CIDByteRound

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

theorem copyCID {k : Identity} (e : Loaded l a) (c : Children Cpu)
    (seg : Segment a.b (bytes s.mem) cur last wire) (nonempty : wire ≠ []) (small : wire.length ≤ 20)
    (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (cidByteOffset k))
    (sp : s.regs.rsp = a.b.fp os.profile)
    (src : s.regs.r12 = cur) (slot : s.regs.rdi = a.b.slot os.profile) (len : s.regs.r8 = BitVec.ofNat 64 wire.length)
    (index : s.regs.r9 = 0) :
    ∃ t, Route engine os.profile a.b c
      ((copyLog (cidByteLog k os.profile a.b cur) 0 wire.length).map Observation.step) s t ∧
      CIDByteAt a k s t cur wire wire.length ∧
      t.rip = a.b.entry + BitVec.ofNat 64 (cidByteOffset k + 16) ∧
      Stores t.mem.read (a.b.slot os.profile) wire := by
  have pos : 0 < wire.length := by
    have : wire.length ≠ 0 := by simpa using nonempty
    omega
  have start : CIDByteAt a k s s cur wire 0 := by
    refine ⟨f,live,?_,sp,src,slot,len,index,fun _ _ _ => rfl,rfl,.start _ _ _ _ small⟩
    rw [cidBytePC,if_pos pos]
    exact pc
  obtain ⟨t,path,done⟩ := rounds_run (cpu := engine) (p := os.profile) (b := a.b) (c := c)
    (cidByteLog k os.profile a.b cur) (fun i t => CIDByteAt a k s t cur wire i) wire.length
    (fun _ hi _ h => cidByteRound e c seg hi h) start
  refine ⟨t,path,done,?_,done.filled.complete ?_⟩
  · simpa [cidBytePC] using done.pc
  · intro v
    have atV : bytes t.mem v.toNat = UInt8.ofBitVec (t.mem.read v) :=
      Quic.StreamAdvance.X86_64.bytes_address t.mem v
    rw [atV]

theorem cidCopyCount (k : Identity) (b : Buffers) (p : Profile) (cur : Address) (wire : Wire) :
    (copyLog (cidByteLog k p b cur) 0 wire.length).length =
      wire.length * 5 := by
  exact copyLog_length (cidByteLog k p b cur) (k := 5) (fun _ => rfl) _ _

end Quic.TPRead.X86_64
