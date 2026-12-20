import Proofs.QuicAddRefARM64Equal
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64AddGrant

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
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

variable {fit : representable a.b.q} {t : Arm64.State}

def addOS : OS → AddRef.ARM64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

theorem addVerified (os : OS) : Quic.Baseline.Equal (AddRef.ARM64.contract (addOS os)) := by
  cases os
  · exact AddRef.ARM64.linux_equal
  · exact AddRef.ARM64.windows_equal
  · exact AddRef.ARM64.macos_equal

def addLog (p : Profile) (b : Buffers) : AddLog :=
  let base := b.child .append
  [(base, some (b.packet + 48, 8), none), (base + 4, none, none),
   (base + 8, none, none), (base + 12, some (localPtr p b 64, 8), none),
   (base + 16, some (localPtr p b 64 + 8, 8), none), (base + 20, none, some (recordSlot b, 8)),
   (base + 24, none, some (recordSlot b + 8, 8)), (base + 28, none, none),
   (base + 32, none, some (b.packet + 48, 8)), (base + 36, none, none),
   (base + 40, none, none)]

theorem AtAdd.trace (h : AtAdd a fit s) (e : Loaded l a) (z : AddImage a)
    (run : AddRef.ARM64.Run (a.b.child .append) s t) :
    AddRef.ARM64.trace (a.b.child .append) s = addLog os.profile a.b := by
  have bounds : AddRef.ARM64.footprint := (addVerified os).memoryBounds
  rw [(bounds _ _ _ (h.granted e z) run).1,AddRef.ARM64.publicTrace,h.location e,
    show AddRef.ARM64.packet s = a.b.packet from h.first,
    show AddRef.ARM64.input s = localPtr os.profile a.b 64 from h.second]
  rfl

theorem AtAdd.run (h : AtAdd a fit s) (e : Loaded l a) (z : AddImage a) (rest : Children Arm64.State) :
    ∃ u, AddRef.ARM64.Run (a.b.child .append) s u ∧
      (addChildren a rest).witness .append s u (.inl (addLog os.profile a.b)) ∧
      ∀ v, AddRef.ARM64.Run (a.b.child .append) s v → u = v := by
  have grant := h.granted e z
  have exec : AddRef.ARM64.execution := (addVerified os).terminationAndBounds
  obtain ⟨u,ran⟩ := exec _ _ grant
  have bounds : AddRef.ARM64.footprint := (addVerified os).memoryBounds
  have scope := (bounds _ _ _ grant ran).2.2
  have eq := h.trace e z ran
  rw [eq] at scope
  refine ⟨u,ran,⟨grant,ran,eq.symm,scope⟩,?_⟩
  intro v alt
  exact ran.unique alt

theorem addPacket (m : Arm64.Memory) (b : Buffers) (i : Nat) :
    packetAt b (byteView (bytes m)) i = m.read8 (b.packet + BitVec.ofNat 64 i) := by
  rw [packetAt,byteView,byteAtAddress]
  rfl

theorem AtAdd.effect (h : AtAdd a fit s) (e : Loaded l a) (z : AddImage a)
    (run : AddRef.ARM64.Run (a.b.child .append) s t) :
    Appended a.b fit (bytes s.mem) (bytes t.mem) ∧ RecordOnly a.b (bytes s.mem) (bytes t.mem) := by
  have grant := h.granted e z
  have out : AddRef.ARM64.output := (addVerified os).referenceOutput
  have bounds : AddRef.ARM64.footprint := (addVerified os).memoryBounds
  have packet : AddRef.ARM64.packet s = a.b.packet := h.first
  constructor
  · have result : AddRef.ARM64.referenceBytes s t := out _ _ _ grant run
    unfold AddRef.ARM64.referenceBytes at result
    rw [packet,h.countWord e,h.value e] at result
    intro i hi
    rw [addPacket,show packetAt a.b (byteView (bytes s.mem)) = _ from funext (addPacket s.mem a.b)]
    exact result i hi
  · have keep := (bounds _ _ _ grant run).2.1
    intro v away
    have miss : AddRef.ARM64.ByteOutside s v := by
      rw [AddRef.ARM64.ByteOutside,h.location e,packet]
      exact e.geometry.notWritten h.stage.ready.wire.reach.1 away
    rw [byteAtAddress,byteAtAddress,keep v miss]

end Quic.StreamFrame.ARM64
