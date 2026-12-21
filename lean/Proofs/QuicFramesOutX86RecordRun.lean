import Proofs.QuicFramesOutRecordEffect
import Proofs.QuicFramesOutX86PutReturn
import Proofs.QuicAddRefX86_64Equal
import Proofs.QuicFramesOutGateProtect
import Expected.QuicFramesOutX86GateImage
import Proofs.QuicFramesOutX86RecordGrant

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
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

variable {m : Bytes} {c : Address} {count : UInt64} {t : Cpu}

def recordOS : OS → AddRef.X86_64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

theorem recordVerified (os : OS) : Quic.Baseline.Equal (AddRef.X86_64.contract (recordOS os)) := by
  cases os
  · exact AddRef.X86_64.linux_equal
  · exact AddRef.X86_64.macos_equal
  · exact AddRef.X86_64.windows_equal

def recordLog (p : Profile) (b : Buffers) (count : UInt64) : RecordLog :=
  let base := b.child .record
  [(base, some (b.packet + 48, 8), none), (base + 4, none, none), (base + 7, none, none),
   (base + 11, none, none), (base + 16, some (refKind p b, 8), none),
   (base + 19, some (refKind p b + 8, 8), none), (base + 23, none, some (refAddress b count, 8)),
   (base + 26, none, some (refAddress b count + 8, 8)), (base + 30, none, none),
   (base + 34, none, some (b.packet + 48, 8)), (base + 38, none, none),
   (base + 40, some (childSP p b, 8), none)]

theorem AtRecord.trace (h : AtRecord a m c s) (e : Loaded l a) (z : RecordImage a)
    (data : RecordData a.b m count)
    (run : AddRef.X86_64.Run (a.b.child .record) s t) :
    AddRef.X86_64.trace s = recordLog os.profile a.b count := by
  have bounds : AddRef.X86_64.footprint := (recordVerified os).memoryBounds
  rw [(bounds _ _ _ (h.granted e z data) run).1,AddRef.X86_64.expectedTrace,h.location e data,
    show AddRef.X86_64.packet s = a.b.packet from h.packet,
    show AddRef.X86_64.input s = refKind os.profile a.b from h.kind,h.sp,h.pc]
  rfl

theorem AtRecord.run (h : AtRecord a m c s) (e : Loaded l a) (z : RecordImage a)
    (data : RecordData a.b m count) (rest : Children Cpu) :
    ∃ u, AddRef.X86_64.Run (a.b.child .record) s u ∧
      (recordChildren a rest).witness .record s u (.inl (recordLog os.profile a.b count)) ∧
      ∀ v, AddRef.X86_64.Run (a.b.child .record) s v → u = v := by
  have grant := h.granted e z data
  have exec : AddRef.X86_64.execution := (recordVerified os).terminationAndBounds
  obtain ⟨u,ran⟩ := exec _ _ grant
  have bounds : AddRef.X86_64.footprint := (recordVerified os).memoryBounds
  have scope := (bounds _ _ _ grant ran).2.2
  have eq := h.trace e z data ran
  rw [eq] at scope
  refine ⟨u,ran,⟨grant,ran,eq.symm,scope⟩,?_⟩
  intro v alt
  unfold AddRef.X86_64.Run at ran alt
  exact Option.some.inj (ran.symm.trans alt)

theorem recordPacket (m : Mem) (b : Buffers) (i : Nat) :
    packetAt b (byteView (bytes m)) i = m.read (b.packet + BitVec.ofNat 64 i) := by
  rw [packetAt,byteView,Quic.AppFrames.Registered.byteView,byteAtAddress]
  rfl

theorem AtRecord.effect (h : AtRecord a m c s) (e : Loaded l a) (z : RecordImage a)
    (data : RecordData a.b m count)
    (run : AddRef.X86_64.Run (a.b.child .record) s t) :
    Appended a.b c count (bytes s.mem) (bytes t.mem) ∧ RecordOnly a.b (bytes s.mem) (bytes t.mem) := by
  have grant := h.granted e z data
  have out : AddRef.X86_64.output := (recordVerified os).referenceOutput
  have bounds : AddRef.X86_64.footprint := (recordVerified os).memoryBounds
  have packet : AddRef.X86_64.packet s = a.b.packet := h.packet
  constructor
  · have result : AddRef.X86_64.referenceBytes s t := out _ _ _ grant run
    unfold AddRef.X86_64.referenceBytes at result
    rw [packet,h.countWord e data,h.value e data] at result
    intro i hi
    rw [recordPacket,show packetAt a.b (byteView (bytes s.mem)) = _ from funext (recordPacket s.mem a.b)]
    exact result i hi
  · have keep := (bounds _ _ _ grant run).2.1
    intro v away
    have miss : AddRef.X86_64.ByteOutside s v := by
      rw [AddRef.X86_64.ByteOutside,h.location e data,packet]
      exact e.geometry.notWritten data.space away
    rw [byteAtAddress,byteAtAddress,keep v miss]

end Quic.FramesOut.X86_64
