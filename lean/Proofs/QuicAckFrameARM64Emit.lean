import Proofs.QuicAckFrameARM64CopyScope

namespace Quic.AckFrame.ARM64

open Arm64
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {v : Varint}


open Quic.Put24.Contract (Profile)
variable {off : Nat}

noncomputable def emitLog (p : Profile) (b : Buffers) (k : Fin 6) (v : Varint) (off : Nat) :
    List (Observation CallLog) :=
  transferLog p b k v ++
    (copyLog p b k off (Varint.encodeList v).length).map Observation.step

structure Emitted {os : OS} (a : Invocation os)
    (k : Fin 6) (v : Varint) (off : Nat) (s t : State) : Prop where
  position : At a t (putBegin k + 72)
  packet : Quic.AckFrame.Registered.packet a.b (bytes s.mem) (bytes t.mem) off (Varint.encodeList v)
  keeps : Keeps os.profile a.b (bytes s.mem) (bytes t.mem)
  sp : t.sp = a.b.fp os.profile
  next : reg t 0 = (dest a.b (off+(Varint.encodeList v).length))
  vector : t.vregs = s.vregs
  kept : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 30 → t.regs.read j = s.regs.read j

theorem emit (e : Loaded l a) (z : Environment a) (p : At a s (putBegin k))
    (sp : s.sp = a.b.fp os.profile) (val : reg s 1 = number v) (addr : reg s 0 = (dest a.b off))
    (fit : off + (Varint.encodeList v).length ≤ 1184) :
    ∃ t, Route engine os.profile a.b (children a) (emitLog os.profile a.b k v off) s t ∧
      Emitted a k v off s t := by
  obtain ⟨u,head,h⟩ := transfer e z p sp val addr
  obtain ⟨t,run,c⟩ := copy e h fit
  have scope := copyScope e k (length_le v) fit
  have data := c.data
  have full := Route.append head (Route.block run scope)
  have empty := packet.empty (i := off) (by omega) h.packet
  have pkt := empty.append data.done
  refine ⟨t,full,c.pc,pkt,
    h.keeps.trans (data.stack.keeps e.geometry),c.sp,c.dst,c.vector.trans h.vector,
    fun j hj lt => (c.kept j hj lt).trans (h.kept j hj lt)⟩

end Quic.AckFrame.ARM64
