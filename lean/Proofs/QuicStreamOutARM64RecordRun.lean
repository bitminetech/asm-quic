import Proofs.QuicStreamOutRecordEffect
import Proofs.QuicStreamOutARM64PutReturn
import Proofs.QuicStreamRefARM64Equal
import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutARM64GateImage
import Proofs.QuicStreamOutARM64RecordGrant

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {m : Bytes} {c : Control} {count : UInt64} {t : Arm64.State}

def recordOS : OS → StreamRef.ARM64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

theorem recordVerified (os : OS) : Quic.Baseline.Equal (StreamRef.ARM64.contract (recordOS os)) := by
  cases os
  · exact StreamRef.ARM64.linux_equal
  · exact StreamRef.ARM64.windows_equal
  · exact StreamRef.ARM64.macos_equal

def recordLog (p : Profile) (b : Buffers) (count : UInt64) : RecordLog :=
  let base := b.child .record
  [(base, some (b.packet + 48, 8), none), (base + 4, none, none),
   (base + 8, none, none), (base + 12, some (refKind p b, 1), none),
   (base + 16, some (b.stream, 2), none), (base + 20, some (refSlot p b, 4), none),
   (base + 24, none, none), (base + 28, none, none),
   (base + 32, none, some (refAddress b count, 8)), (base + 36, none, some (refAddress b count + 8, 8)),
   (base + 40, none, none), (base + 44, none, some (b.packet + 48, 8)),
   (base + 48, none, none), (base + 52, none, none)]

theorem AtRecord.trace (h : AtRecord a m c s) (e : Loaded l a) (z : RecordImage a)
    (data : RecordData a.b m count)
    (run : StreamRef.ARM64.Run (a.b.child .record) s t) :
    StreamRef.ARM64.trace (a.b.child .record) s = recordLog os.profile a.b count := by
  have bounds : StreamRef.ARM64.footprint := (recordVerified os).memoryBounds
  rw [(bounds _ _ _ (h.granted e z data) run).1,StreamRef.ARM64.publicTrace,h.location e data,
    show StreamRef.ARM64.packet s = a.b.packet from h.packet,
    show StreamRef.ARM64.kindPtr s = refKind os.profile a.b from h.kind,
    show StreamRef.ARM64.generationPtr s = a.b.stream from h.generation,
    show StreamRef.ARM64.slotPtr s = refSlot os.profile a.b from h.slot]
  rfl

theorem AtRecord.run (h : AtRecord a m c s) (e : Loaded l a) (z : RecordImage a)
    (data : RecordData a.b m count) (rest : Children Arm64.State) :
    ∃ u, StreamRef.ARM64.Run (a.b.child .record) s u ∧
      (recordChildren a rest).witness .record s u (.inl (recordLog os.profile a.b count)) ∧
      ∀ v, StreamRef.ARM64.Run (a.b.child .record) s v → u = v := by
  have grant := h.granted e z data
  have exec : StreamRef.ARM64.execution := (recordVerified os).terminationAndBounds
  obtain ⟨u,ran⟩ := exec _ _ grant
  have bounds : StreamRef.ARM64.footprint := (recordVerified os).memoryBounds
  have scope := (bounds _ _ _ grant ran).2.2
  have eq := h.trace e z data ran
  rw [eq] at scope
  refine ⟨u,ran,⟨grant,ran,eq.symm,scope⟩,?_⟩
  intro v alt
  exact ran.unique alt

theorem recordPacket (m : Arm64.Memory) (b : Buffers) (i : Nat) :
    packetAt b (byteView (bytes m)) i = m.read8 (b.packet + BitVec.ofNat 64 i) := by
  rw [packetAt,byteView,byteAtAddress]
  rfl

theorem AtRecord.effect (h : AtRecord a m c s) (e : Loaded l a) (z : RecordImage a)
    (data : RecordData a.b m count)
    (run : StreamRef.ARM64.Run (a.b.child .record) s t) :
    Appended a.b c count (bytes s.mem) (bytes t.mem) ∧ RecordOnly a.b (bytes s.mem) (bytes t.mem) := by
  have grant := h.granted e z data
  have out : StreamRef.ARM64.output := (recordVerified os).referenceOutput
  have bounds : StreamRef.ARM64.footprint := (recordVerified os).memoryBounds
  have packet : StreamRef.ARM64.packet s = a.b.packet := h.packet
  constructor
  · have result : StreamRef.ARM64.referenceBytes s t := out _ _ _ grant run
    unfold StreamRef.ARM64.referenceBytes at result
    rw [packet,h.countWord e data,h.value e data] at result
    intro i hi
    rw [recordPacket,show packetAt a.b (byteView (bytes s.mem)) = _ from funext (recordPacket s.mem a.b)]
    exact result i hi
  · have keep := (bounds _ _ _ grant run).2.1
    intro v away
    have miss : StreamRef.ARM64.ByteOutside s v := by
      rw [StreamRef.ARM64.ByteOutside,h.location e data,packet]
      exact e.geometry.notWritten data.space away
    rw [byteAtAddress,byteAtAddress,keep v miss]

end Quic.StreamOut.ARM64
