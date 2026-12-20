import Proofs.QuicAddRefX86_64Equal
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86AddGrant

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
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

variable {fit : representable a.b.q} {t : Cpu}

def addOS : OS → AddRef.X86_64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

theorem addVerified (os : OS) : Quic.Baseline.Equal (AddRef.X86_64.contract (addOS os)) := by
  cases os
  · exact AddRef.X86_64.linux_equal
  · exact AddRef.X86_64.macos_equal
  · exact AddRef.X86_64.windows_equal

def addLog (p : Profile) (b : Buffers) : AddLog :=
  let base := b.child .append
  [(base, some (b.packet + 48, 8), none), (base + 4, none, none), (base + 7, none, none),
   (base + 11, none, none), (base + 16, some (localPtr p b 64, 8), none),
   (base + 19, some (localPtr p b 64 + 8, 8), none), (base + 23, none, some (recordSlot b, 8)),
   (base + 26, none, some (recordSlot b + 8, 8)), (base + 30, none, none),
   (base + 34, none, some (b.packet + 48, 8)), (base + 38, none, none),
   (base + 40, some (childSP p b, 8), none)]

theorem AtAdd.trace (h : AtAdd a fit s) (e : Loaded l a) (z : AddImage a)
    (run : AddRef.X86_64.Run (a.b.child .append) s t) :
    AddRef.X86_64.trace s = addLog os.profile a.b := by
  have bounds : AddRef.X86_64.footprint := (addVerified os).memoryBounds
  rw [(bounds _ _ _ (h.granted e z) run).1,AddRef.X86_64.expectedTrace,h.location e,
    show AddRef.X86_64.packet s = a.b.packet from h.first,
    show AddRef.X86_64.input s = localPtr os.profile a.b 64 from h.second,h.sp,h.pc]
  rfl

theorem AtAdd.run (h : AtAdd a fit s) (e : Loaded l a) (z : AddImage a) (rest : Children Cpu) :
    ∃ u, AddRef.X86_64.Run (a.b.child .append) s u ∧
      (addChildren a rest).witness .append s u (.inl (addLog os.profile a.b)) ∧
      ∀ v, AddRef.X86_64.Run (a.b.child .append) s v → u = v := by
  have grant := h.granted e z
  have exec : AddRef.X86_64.execution := (addVerified os).terminationAndBounds
  obtain ⟨u,ran⟩ := exec _ _ grant
  have bounds : AddRef.X86_64.footprint := (addVerified os).memoryBounds
  have scope := (bounds _ _ _ grant ran).2.2
  have eq := h.trace e z ran
  rw [eq] at scope
  refine ⟨u,ran,⟨grant,ran,eq.symm,scope⟩,?_⟩
  intro v alt
  unfold AddRef.X86_64.Run at ran alt
  exact Option.some.inj (ran.symm.trans alt)

theorem addPacket (m : Mem) (b : Buffers) (i : Nat) :
    packetAt b (byteView (bytes m)) i = m.read (b.packet + BitVec.ofNat 64 i) := by
  rw [packetAt,byteView,byteAtAddress]
  rfl

theorem AtAdd.effect (h : AtAdd a fit s) (e : Loaded l a) (z : AddImage a)
    (run : AddRef.X86_64.Run (a.b.child .append) s t) :
    Appended a.b fit (bytes s.mem) (bytes t.mem) ∧ RecordOnly a.b (bytes s.mem) (bytes t.mem) := by
  have grant := h.granted e z
  have out : AddRef.X86_64.output := (addVerified os).referenceOutput
  have bounds : AddRef.X86_64.footprint := (addVerified os).memoryBounds
  have packet : AddRef.X86_64.packet s = a.b.packet := h.first
  constructor
  · have result : AddRef.X86_64.referenceBytes s t := out _ _ _ grant run
    unfold AddRef.X86_64.referenceBytes at result
    rw [packet,h.countWord e,h.value e] at result
    intro i hi
    rw [addPacket,show packetAt a.b (byteView (bytes s.mem)) = _ from funext (addPacket s.mem a.b)]
    exact result i hi
  · have keep := (bounds _ _ _ grant run).2.1
    intro v away
    have miss : AddRef.X86_64.ByteOutside s v := by
      rw [AddRef.X86_64.ByteOutside,h.location e,packet]
      exact e.geometry.notWritten h.stage.ready.wire.reach.1 away
    rw [byteAtAddress,byteAtAddress,keep v miss]

end Quic.StreamFrame.X86_64
