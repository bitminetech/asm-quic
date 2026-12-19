import Proofs.QuicAckFrameX86SendScope

namespace Quic.AckFrame.X86_64

open X86
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {v : Varint}


open Quic.Put24.Contract (Profile)
open EthLib.Networking.Quic (Varint.encodeList)

variable {dst : Address}

noncomputable def transferLog (p : Profile) (b : Buffers) (k : Fin 6) (v : Varint) :
    List (Observation CallLog) :=
  (sendLog p b k).map Observation.step ++
    [.nested .put (putLog p b (b.entry + BitVec.ofNat 64 (putBegin k + 39)) v)]

structure Encoded {os : OS} (a : Invocation os)
    (k : Fin 6) (v : Varint) (dst : Address) (s t : Cpu) : Prop where
  position : At a t (putBegin k + 39)
  packet : SamePacket a.b (bytes s.mem) (bytes t.mem)
  keeps : Keeps os.profile a.b (bytes s.mem) (bytes t.mem)
  cursor : wordAt (bytes t.mem) (a.b.cursor os.profile) = dst
  size : wordAt (bytes t.mem) (a.b.out os.profile) = BitVec.ofNat 64 (Varint.encodeList v).length
  wire : ContainsWire os.profile a.b (bytes t.mem) v

  sp : t.regs.rsp = a.b.fp os.profile
  zero : t.regs.rax = 0
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s
  kept : ∀ j, Quic.HeapFree.X86_64.preserved j → t.regs.get j = s.regs.get j

theorem transfer (e : Loaded l a) (z : Environment a) (p : At a s (putBegin k))
    (sp : s.regs.rsp = a.b.fp os.profile) (val : s.regs.rsi = number v) (dest : s.regs.rdi = dst) :
    ∃ t, Route engine os.profile a.b (children a) (transferLog os.profile a.b k v) s t ∧
      Encoded a k v dst s t := by
  obtain ⟨u,steps,h⟩ := send e z p sp val dest
  obtain ⟨t,route,back⟩ := h.ready.invoke e z
  have g := e.geometry
  have run := Route.append (Route.block steps (sendScope e k)) route
  rw [fromPut e k] at run
  have pc := back.pc
  rw [fromPut e k] at pc
  refine ⟨t,run,⟨pc,back.live,back.framed⟩,h.memory.packet.trans (back.result.packet g),
    h.memory.keeps.trans (back.result.keeps g),(back.result.cursor g).trans h.memory.dest,
    back.result.size,back.result.wire,
    back.sp,back.zero,back.ambient.trans h.ambient,?_⟩
  intro j hj
  rw [← h.kept j hj,back.kept]
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Quic.AckFrame.X86_64
