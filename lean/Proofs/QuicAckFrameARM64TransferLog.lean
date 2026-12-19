import Proofs.QuicAckFrameARM64SendScope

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
open EthLib.Networking.Quic (Varint.encodeList)

variable {dst : Address}

noncomputable def transferLog (p : Profile) (b : Buffers) (k : Fin 6) (v : Varint) :
    List (Observation CallLog) :=
  (sendLog p b k).map Observation.step ++
    [.nested .put (putLog p b (b.entry + BitVec.ofNat 64 (putBegin k + 32)) v)]

structure Encoded {os : OS} (a : Invocation os)
    (k : Fin 6) (v : Varint) (dst : Address) (s t : State) : Prop where
  position : At a t (putBegin k + 32)
  packet : SamePacket a.b (bytes s.mem) (bytes t.mem)
  keeps : Keeps os.profile a.b (bytes s.mem) (bytes t.mem)
  cursor : wordAt (bytes t.mem) (a.b.cursor os.profile) = dst
  size : wordAt (bytes t.mem) (a.b.out os.profile) = BitVec.ofNat 64 (Varint.encodeList v).length
  wire : ContainsWire os.profile a.b (bytes t.mem) v

  sp : t.sp = a.b.fp os.profile
  zero : reg t 0 = 0
  vector : t.vregs = s.vregs
  kept : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 30 → t.regs.read j = s.regs.read j

theorem transfer (e : Loaded l a) (z : Environment a) (p : At a s (putBegin k))
    (sp : s.sp = a.b.fp os.profile) (val : reg s 1 = number v) (dest : reg s 0 = dst) :
    ∃ t, Route engine os.profile a.b (children a) (transferLog os.profile a.b k v) s t ∧
      Encoded a k v dst s t := by
  obtain ⟨u,steps,h⟩ := send e p sp val dest
  obtain ⟨t,route,back⟩ := h.ready.invoke e z
  have g := e.geometry
  have run := Route.append (Route.block steps (sendScope e k)) route
  rw [fromPut e k] at run
  have pc := back.pc
  rw [fromPut e k] at pc
  refine ⟨t,run,⟨pc,back.live,back.framed⟩,h.memory.packet.trans (back.result.packet g),
    h.memory.keeps.trans (back.result.keeps g),(back.result.cursor g).trans h.memory.dest,
    back.result.size,back.result.wire,
    ?_,back.zero,back.vectors.trans h.vector,fun j hj lt => (back.kept j hj).trans (h.kept j hj lt)⟩
  rw [back.sp,h.ready.sp,Buffers.childSP,show os.profile.stack = 0 by cases os <;> rfl]
  simp

end Quic.AckFrame.ARM64
