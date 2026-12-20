import Proofs.QuicStreamOutRecordEffect
import Proofs.QuicStreamOutX86PutReturn
import Proofs.QuicStreamRefX86_64Equal
import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutX86GateImage
import Proofs.QuicStreamOutX86RecordGrant

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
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
variable {ring : Load os.profile}

variable {m : Bytes} {c : Control} {count : UInt64} {t : Cpu}

def recordOS : OS → StreamRef.X86_64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

theorem recordVerified (os : OS) : Quic.Baseline.Equal (StreamRef.X86_64.contract (recordOS os)) := by
  cases os
  · exact StreamRef.X86_64.linux_equal
  · exact StreamRef.X86_64.macos_equal
  · exact StreamRef.X86_64.windows_equal

def recordLog (p : Profile) (b : Buffers) (count : UInt64) : RecordLog :=
  let base := b.child .record
  [(base, some (b.packet + 48, 8), none),
   (base + 4, none, none),
   (base + 7, none, none),
   (base + 11, none, none),
   (base + 16, some (refKind p b, 1), none),
   (base + 19, some (b.stream, 2), none),
   (base + 22, none, none),
   (base + 25, none, none),
   (base + 27, some (refSlot p b, 4), none),
   (base + 29, none, none),
   (base + 33, none, none),
   (base + 36, none, some (refAddress b count, 8)),
   (base + 39, none, some (refAddress b count + 8, 8)),
   (base + 47, none, none),
   (base + 51, none, some (b.packet + 48, 8)),
   (base + 55, none, none),
   (base + 57, some (childSP p b, 8), none)]

theorem AtRecord.trace (h : AtRecord a m c s) (e : Loaded l a) (z : RecordImage a)
    (data : RecordData a.b m count)
    (run : StreamRef.X86_64.Run (a.b.child .record) s t) :
    StreamRef.X86_64.trace s = recordLog os.profile a.b count := by
  have bounds : StreamRef.X86_64.footprint := (recordVerified os).memoryBounds
  rw [(bounds _ _ _ (h.granted e z data) run).1,StreamRef.X86_64.expectedTrace,h.location e data,
    show StreamRef.X86_64.packet s = a.b.packet from h.packet,
    show StreamRef.X86_64.kindPtr s = refKind os.profile a.b from h.kind,
    show StreamRef.X86_64.generationPtr s = a.b.stream from h.generation,
    show StreamRef.X86_64.slotPtr s = refSlot os.profile a.b from h.slot,h.sp,h.pc]
  rfl

theorem AtRecord.run (h : AtRecord a m c s) (e : Loaded l a) (z : RecordImage a)
    (data : RecordData a.b m count) (rest : Children Cpu) :
    ∃ u, StreamRef.X86_64.Run (a.b.child .record) s u ∧
      (recordChildren a rest).witness .record s u (.inl (recordLog os.profile a.b count)) ∧
      ∀ v, StreamRef.X86_64.Run (a.b.child .record) s v → u = v := by
  have grant := h.granted e z data
  have exec : StreamRef.X86_64.execution := (recordVerified os).terminationAndBounds
  obtain ⟨u,ran⟩ := exec _ _ grant
  have bounds : StreamRef.X86_64.footprint := (recordVerified os).memoryBounds
  have scope := (bounds _ _ _ grant ran).2.2
  have eq := h.trace e z data ran
  rw [eq] at scope
  refine ⟨u,ran,⟨grant,ran,eq.symm,scope⟩,?_⟩
  intro v alt
  unfold StreamRef.X86_64.Run at ran alt
  exact Option.some.inj (ran.symm.trans alt)

theorem recordPacket (m : Mem) (b : Buffers) (i : Nat) :
    packetAt b (byteView (bytes m)) i = m.read (b.packet + BitVec.ofNat 64 i) := by
  rw [packetAt,byteView,byteAtAddress]
  rfl

theorem AtRecord.effect (h : AtRecord a m c s) (e : Loaded l a) (z : RecordImage a)
    (data : RecordData a.b m count)
    (run : StreamRef.X86_64.Run (a.b.child .record) s t) :
    Appended a.b c count (bytes s.mem) (bytes t.mem) ∧ RecordOnly a.b (bytes s.mem) (bytes t.mem) := by
  have grant := h.granted e z data
  have out : StreamRef.X86_64.output := (recordVerified os).referenceOutput
  have bounds : StreamRef.X86_64.footprint := (recordVerified os).memoryBounds
  have packet : StreamRef.X86_64.packet s = a.b.packet := h.packet
  constructor
  · have result : StreamRef.X86_64.referenceBytes s t := out _ _ _ grant run
    unfold StreamRef.X86_64.referenceBytes at result
    rw [packet,h.countWord e data,h.value e data] at result
    intro i hi
    rw [recordPacket,show packetAt a.b (byteView (bytes s.mem)) = _ from funext (recordPacket s.mem a.b)]
    exact result i hi
  · have keep := (bounds _ _ _ grant run).2.1
    intro v away
    have miss : StreamRef.X86_64.ByteOutside s v := by
      rw [StreamRef.X86_64.ByteOutside,h.location e data,packet]
      exact e.geometry.notWritten data.space away
    rw [byteAtAddress,byteAtAddress,keep v miss]

end Quic.StreamOut.X86_64
