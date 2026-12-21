import Proofs.QuicStreamTellX86Delivered
import Proofs.QuicStreamTellShift

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Cpu} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

open Quic.StreamAdvance.X86_64 (MemoryFrame)

theorem byteRead (m : Mem) (v q : Address) (value : BitVec 8) :
    (m.write v value).read q =
      if q = v then value else m.read q := by
  by_cases h : q = v
  · subst q; simp [Mem.write,Mem.read]
  · simp [Mem.write,Mem.read,h,Ne.symm h]

theorem byteWrite (m : Mem) (v : Address) (value : BitVec 8) :
    ByteWrite (bytes m) (bytes (m.write v value)) v (UInt8.ofBitVec (value)) := by
  intro q
  have addr (m : Mem) : bytes m q.toNat = UInt8.ofBitVec (m.read q) :=
    Quic.StreamAdvance.X86_64.bytes_address m q
  rw [addr,addr,byteRead]
  split <;> rfl

theorem byteFrame (m : Mem) {v : Address} (ok : Writable os.profile a.b v) (value : BitVec 8) :
    MemoryFrame (Writable os.profile a.b) m (m.write v value) := by
  intro q h
  rw [byteRead,if_neg (show q ≠ v from fun eq => h (eq.symm ▸ ok))]

end Quic.StreamTell.X86_64
