import Proofs.QuicOnAckARM64PrepareSample
import Proofs.QuicOnAckARM64SampleStop
import Proofs.QuicOnAckSampleLink
import Proofs.QuicOnAckARM64Launch

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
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
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v w : Address} {q : Request}

def sampleText (b : Buffers) : Region := ⟨b.child .rtt,188⟩

structure SampleImage {os : OS} (a : Invocation os) : Prop where
  valid : (sampleText a.b).Valid
  fixed : ∀ v, (sampleText a.b).Contains v → untouched os.profile a.b v
  child : RTTSample.ARM64.HasImage (a.b.child .rtt) a.initial.mem

def sampleOS : OS → RTTSample.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def sampleLoad {os : OS} (l : Load os.profile) : Load (sampleOS os).profile := by
  cases os <;> exact l

structure AtSample (a : Invocation os) (m : Bytes) (slots : List (Nat × Address)) (v w : Address)
    (s : Arm64.State) : Prop extends Launched a m (sampleSlots os.profile v w slots) .sample s where
  args : SampleRegs a s

theorem enterSample (e : Loaded l a) (h : Active a q s (callOffset .sample))
    (bank : Installed os.profile a.b m (bytes s.mem) (sampleSlots os.profile v w slots))
    (args : SampleRegs a s) :
    let t := invoke a.b .sample s
    Path engine os.profile a.b [callEvent a.b .sample] s t ∧ AtSample a m slots v w t := by
  intro t
  have start := launch .sample e h bank
  exact ⟨start.1,start.2,⟨args.conn,args.latest,args.delay,args.now⟩⟩

open Quic.StreamFree.Registered (readsImage)

theorem AtSample.linked (h : AtSample a m slots v w s) (e : Loaded l a) :
    RTTSample.Registered.LinkedCall os.profile (a.calls (Call.sample.index os.profile)) s.mem.read8 a.b.connection := by
  have im : readsImage s.mem.read8 a.b.entry (fetchImage os.profile) := by
    exact (h.frame.text e).linked
  exact sampleLinked e.geometry e.incoming.1 e.located e.link im

theorem AtSample.child (h : AtSample a m slots v w s) (z : SampleImage a) :
    RTTSample.ARM64.HasImage (a.b.child .rtt) s.mem := by
  intro i
  obtain ⟨aligned,executable,fetched⟩ := z.child i
  refine ⟨aligned,(Quic.StreamAdvance.ARM64.MemoryFrame.executable h.frame _ _).trans executable,?_⟩
  rw [← fetched,Quic.StreamAdvance.ARM64.MemoryFrame.read32 h.frame]
  intro j hj
  unfold RTTSample.relativeAddress
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have bound : i.val < 47 := i.isLt
  exact (z.fixed _ (offset_in z.valid
    (show inside (sampleText a.b) (a.b.child .rtt) 188 from ⟨Nat.le_refl _,Nat.le_refl _⟩)
    (show 4*i.val+j < 188 by omega))).notWritable

end Quic.OnAck.ARM64
