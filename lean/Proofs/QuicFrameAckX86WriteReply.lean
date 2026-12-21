import Proofs.QuicFrameAckSingleReply
import Proofs.QuicFrameAckX86SingleRun
import Proofs.QuicFrameAckX86SingleGrant
namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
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
open Quic.TPRead (copy_size)
open Quic.TPRead.Registered (Before before_append before_cons before_nil before_flatMap before_site count)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

open Quic.Vget (TraceEvent)

open Quic.TPRead (Stores window)
open Quic.TPRead.Registered (count_eq readsImage)

open Quic.TPRead (scratch_width)
open Quic.TPRead.Registered (decodedStatus decodedMemory decoderStatus decoderMemory)

theorem writeReply (e : Loaded l a) (f : Framed a s)
    (mem : t.mem = decodedMemory wire s.mem (fun w v =>
      (s.mem.writeSize .q (arg os.profile a.b 16) w).writeSize .q (arg os.profile a.b 24) v)) :
    Framed a t ∧ bytes t.mem = replyBytes os.profile a.b (bytes s.mem) wire := by
  unfold replyBytes decodedMemory at *
  cases eq : (EthLib.Networking.Quic.Varint.decodeList wire).toOption <;> rw [eq] at mem
  · change t.mem = s.mem at mem
    unfold Framed
    rw [mem]
    exact ⟨f,rfl⟩
  · rename_i pair
    obtain ⟨n,ys⟩ := pair
    let w := BitVec.ofNat 64 (Quic.TPRead.width wire)
    let v := BitVec.ofNat 64 n.val
    let mid := {s with mem := s.mem.writeSize .q (arg os.profile a.b 16) w}
    obtain ⟨f1,first⟩ := store_at (t := mid) (w := w) e f (e.geometry.argWrite (i := 16) (by decide)) rfl
    obtain ⟨f2,second⟩ := store_at (t := t) (w := v) e f1 (e.geometry.argWrite (i := 24) (by decide)) mem
    refine ⟨f2,?_⟩
    rw [second,first]

end Quic.FrameAck.X86_64
