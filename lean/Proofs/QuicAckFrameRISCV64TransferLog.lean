import Proofs.QuicAckFrameRISCV64SendScope

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}


open Quic.Put24.Contract (Profile)
open EthLib.Networking.Quic (Varint.encodeList)

variable {dst : Address}

noncomputable def transferLog (p : Profile) (b : Buffers) (k : Fin 6) (v : Varint) :
    List (Observation CallLog) :=
  (sendLog p b k).map Observation.step ++
    [.nested .put (putLog p b (b.entry + BitVec.ofNat 64 (putBegin k + 18)) v)]

structure Encoded (l : Load .linuxRV) (a : Invocation)
    (k : Fin 6) (v : Varint) (dst : Address) (s t : RAMMachine) : Prop where
  position : At (a := a) l t (putBegin k + 18)
  stable : Stable .linuxRV a.b (bytes a t) (bytes a s)
  packet : SamePacket a.b (bytes a s) (bytes a t)
  keeps : Keeps .linuxRV a.b (bytes a s) (bytes a t)
  cursor : wordAt (bytes a t) (a.b.cursor .linuxRV) = dst
  size : wordAt (bytes a t) (a.b.out .linuxRV) = BitVec.ofNat 64 (Varint.encodeList v).length
  wire : ContainsWire .linuxRV a.b (bytes a t) v

  sp : HasWord t 2 (a.b.fp .linuxRV)
  zero : HasWord t 10 0
  kept : ∀ j, ¬ (ScratchRegister j ∨ j = .x1) → t.regs.get? j = s.regs.get? j

theorem transfer (e : Loaded l a) (z : Environment a) (p : At (a := a) l s (putBegin k))
    (sp : HasWord s 2 (a.b.fp .linuxRV)) (val : HasWord s 11 (number v)) (dest : HasWord s 10 dst) :
    ∃ t, Route engine .linuxRV a.b (children a z) (transferLog .linuxRV a.b k v) s t ∧
      Encoded l a k v dst s t := by
  obtain ⟨u,steps,h⟩ := send e z p sp val dest
  obtain ⟨t,route,back⟩ := h.ready.invoke e z
  have g := e.geometry
  have run := Route.append (Route.block steps.path (sendScope e k)) route
  rw [fromPut e k] at run
  have pc := back.pc
  rw [fromPut e k] at pc

  rw [e.located.entry] at pc
  have stk : u.regs.get? .x2 = some (a.b.fp .linuxRV) := by
    rw [h.ready.sp,Buffers.childSP]
    simp [Profile.stack]
  refine ⟨t,run,⟨pc,back.framed⟩,h.memory.stable.compose (back.result.stable g),
    h.memory.packet.trans (back.result.packet g),
    h.memory.keeps.trans (back.result.keeps g),(back.result.cursor g).trans h.memory.dest,
    back.result.size,back.result.wire,
    ?_,back.zero,?_⟩
  · exact (back.kept .x2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans stk
  · intro j hj
    refine Eq.trans (back.kept j ?_ ?_ ?_ ?_ ?_ ?_) (h.kept j ?_ ?_ ?_ ?_ ?_ ?_) <;>
      intro eq <;> subst j <;> apply hj <;> simp [ScratchRegister]

end Quic.AckFrame.RISCV64
