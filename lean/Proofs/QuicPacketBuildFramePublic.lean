import Proofs.QuicPacketBuildFrameReply
import Expected.QuicPacketBuildPublic

namespace Quic.PacketBuild.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.StreamFree.Registered (wordAt wordWritten wordPreserved written submem subvalid)
open Quic.StreamRead (address)
open Quic.AppFrames.Registered (Slot SlotWords Views)

variable {p : Profile} {b : Buffers} {m t : Bytes} {prior now : Word}
    {slots : List (Nat × Address)} {xs : List UInt8} {gap n : Nat}
    {r : Address} {targets : FrameTargets} {header payload : Nat → Prop}

open Quic.AppFrames.Registered (byteView)

def Headers (b : Buffers) (m t : Bytes) (pub : Nat → Prop) :=
  ∀ i, pub i → StreamRead.headerFits b.q.arena i →
    StreamRead.metadata (wordAt m) b.arena i = StreamRead.metadata (wordAt t) b.arena i

theorem HeaderWritten.headers (h : HeaderWritten p b m t slots xs gap) (g : Geometry p b) :
    Headers b t m header := by
  intro i _ hi
  have fit : i+16 ≤ b.q.arena := hi.2.2
  have same (j : Nat) (lim : j+8 ≤ b.q.arena) :
      wordAt t (address b.arena j) = wordAt m (address b.arena j) :=
    sameWord g.state (inside_offset g.state (d := j) lim (by decide)) (h.state g)
  unfold StreamRead.metadata
  rw [same i (by omega),same (i+8) (by omega)]

theorem HeaderWritten.scheduleEq (h : HeaderWritten p b m t slots xs gap) (g : Geometry p b)
    (old : Views prior m) (cur : Views now t) :
    schedule b now = schedule b prior := by
  unfold schedule
  apply List.map_congr_left
  intro x hx
  have same (i : Nat) (fit : i+8 ≤ 352) := h.same g old cur _ (g.streamRead hx fit)
  unfold publicSlot
  dsimp only
  erw [same 24 (by decide),same 32 (by decide),same 48 (by decide),same 128 (by decide),
    same 104 (by decide),same 96 (by decide),same 120 (by decide)]
  rfl

theorem Selected.gapEq (s : Selected b m xs gap) : gap = if b.space = 2 then 0 else 2 := by
  have eq := s.headerEq
  have space : (readRequest b m).frames.space = b.space := rfl
  unfold PacketBuild.header at eq
  split at eq
  · next short =>
    rw [if_pos (space ▸ short)]
    exact (congrArg Header.gap eq).symm
  · next long =>
    rw [if_neg (space ▸ long)]
    split at eq
    · split at eq
      · exact (congrArg Header.gap eq).symm
      · have bad : false = true := congrArg Header.ready eq
        contradiction
    · exact (congrArg Header.gap eq).symm

def recordBeforeFrames (b : Buffers) : StreamOut.Packet := fun i =>
  if i < 8 then word b.start i
  else if i < 16 then word (payloadStart b-b.start) (i-8)
  else if 24 ≤ i ∧ i < 32 then AddRef.littleEndianByte b.number.toBitVec (i-24)
  else if 32 ≤ i ∧ i < 40 then word b.space (i-32)
  else if 56 ≤ i ∧ i < 64 then word (if b.space = 2 then 0 else payloadStart b-6) (i-56)
  else 0

theorem HeaderWritten.publicPacket (h : HeaderWritten p b m t slots xs gap)
    (g : Geometry p b) (s : Selected b m xs gap) (i : Nat) (hi : i < 160) :
    packetAt b (byteView t) i = recordBeforeFrames b i := by
  have atEnd : b.start+(xs.length+gap+4) = payloadStart b := s.cursor
  have sz : (completeHeader b xs gap).size = payloadStart b-b.start := by
    rw [completeSize,sizeWithPN];omega
  have offset : (completeHeader b xs gap).lengthAt b.start =
      if b.space = 2 then 0 else payloadStart b-6 := by
    simp only [Header.lengthAt,completeHeader,s.gapEq] at atEnd ⊢
    by_cases short : b.space = 2 <;> simp [short] at atEnd ⊢ <;> omega
  rw [h.prepared g i hi,packet,sz]
  change (if i < 8 then word b.start i else if i < 16 then word (payloadStart b-b.start) (i-8)
    else if 24 ≤ i ∧ i < 32 then AddRef.littleEndianByte b.number.toBitVec (i-24)
    else if 32 ≤ i ∧ i < 40 then word b.space (i-32)
    else if 56 ≤ i ∧ i < 64 then word ((completeHeader b xs gap).lengthAt b.start) (i-56)
    else 0) = _
  rw [offset]
  rfl

end Quic.PacketBuild.Registered
