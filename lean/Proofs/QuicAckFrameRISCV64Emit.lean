import Proofs.QuicAckFrameRISCV64CopyScope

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
variable {off : Nat}

noncomputable def emitLog (b : Buffers) (k : Fin 6) (v : Varint) (off : Nat) :
    List (Observation CallLog) :=
  transferLog .linuxRV b k v ++
    (copyLog b k off (Varint.encodeList v).length).map Observation.step

structure Emitted (l : Load .linuxRV) (a : Invocation)
    (k : Fin 6) (v : Varint) (off : Nat) (s t : RAMMachine) : Prop where
  position : At (a := a) l t (putBegin k + 72)
  stable : Stable .linuxRV a.b (bytes a t) (bytes a s)
  packet : Quic.AckFrame.Registered.packet a.b (bytes a s) (bytes a t) off (Varint.encodeList v)
  keeps : Keeps .linuxRV a.b (bytes a s) (bytes a t)
  sp : HasWord t 2 (a.b.fp .linuxRV)
  next : HasWord t 10 (dest a.b (off+(Varint.encodeList v).length))
  kept : ∀ j, ¬ (ScratchRegister j ∨ j = .x1) → t.regs.get? j = s.regs.get? j

theorem emit (e : Loaded l a) (z : Environment a) (p : At (a := a) l s (putBegin k))
    (sp : HasWord s 2 (a.b.fp .linuxRV)) (val : HasWord s 11 (number v)) (addr : HasWord s 10 (dest a.b off))
    (fit : off + (Varint.encodeList v).length ≤ 1184) :
    ∃ t, Route engine .linuxRV a.b (children a z) (emitLog a.b k v off) s t ∧
      Emitted l a k v off s t := by
  obtain ⟨u,head,h⟩ := transfer e z p sp val addr
  obtain ⟨t,run,c⟩ := copy e h fit
  have scope := copyScope e k (length_le v) fit
  have data := c.data
  have full := Route.append head (Route.block run.path scope)
  have empty := packet.empty (i := off) (by omega) h.packet
  have pkt := empty.append data.done
  refine ⟨t,full,c.pc,h.stable.compose data.stable,pkt,
    h.keeps.trans (data.stack.keeps e.geometry),c.sp,c.dst,
    fun j hj => (c.kept j hj).trans (h.kept j hj)⟩

end Quic.AckFrame.RISCV64
