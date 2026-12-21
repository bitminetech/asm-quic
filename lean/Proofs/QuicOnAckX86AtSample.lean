import Proofs.QuicOnAckX86PrepareSample
import Proofs.QuicOnAckX86SampleStop
import Proofs.QuicOnAckSampleLink
import Proofs.QuicOnAckX86Launch

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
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
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v w : Address} {q : Request}

def sampleText (b : Buffers) : Region := ⟨b.child .rtt,239⟩

structure SampleImage {os : OS} (a : Invocation os) : Prop where
  valid : (sampleText a.b).Valid
  fixed : ∀ v, (sampleText a.b).Contains v → untouched os.profile a.b v
  child : Quic.StreamFree.Registered.readsImage a.initial.mem.read (a.b.child .rtt) (RTTSample.X86_64.bytes)
  executable : ∀ v, (sampleText a.b).Contains v → a.executable v ∧ canonical v = true

def sampleOS : OS → RTTSample.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def sampleLoad {os : OS} (l : Load os.profile) : Load (sampleOS os).profile := by
  cases os <;> exact l

structure AtSample (a : Invocation os) (m : Bytes) (slots : List (Nat × Address)) (v w : Address)
    (s : Cpu) : Prop extends Launched a m (sampleSlots os.profile v w slots) .sample s where
  args : SampleRegs a s

theorem enterSample (e : Loaded l a) (z : SampleImage a) (h : Active a q s (callOffset .sample))
    (bank : Installed os.profile a.b m (bytes s.mem) (sampleSlots os.profile v w slots))
    (args : SampleRegs a s) :
    let t := invoke a.b .sample s
    Path engine os.profile a.b [callEvent os.profile a.b .sample] s t ∧ AtSample a m slots v w t := by
  intro t
  have can : canonical (a.b.child Call.sample.kind) = true := by
    exact (z.executable _ (by
      change (a.b.child .rtt).toNat ≤ _ ∧ _ < (a.b.child .rtt).toNat+239
      exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by decide)⟩)).2
  have start := launch .sample e h bank can
  exact ⟨start.1,start.2,⟨args.conn,args.latest,args.delay,args.now⟩⟩

open Quic.StreamFree.Registered (readsImage)

theorem AtSample.linked (h : AtSample a m slots v w s) (e : Loaded l a) :
    RTTSample.Registered.LinkedCall os.profile (a.calls (Call.sample.index os.profile)) s.mem.read a.b.connection := by
  have im : readsImage s.mem.read a.b.entry (fetchImage os.profile) := by
    rw [show fetchImage os.profile = x86Image by cases os <;> rfl]
    exact (h.frame.text e).wrapper
  exact sampleLinked e.geometry e.incoming.1 e.located e.link im

theorem AtSample.child (h : AtSample a m slots v w s) (z : SampleImage a) :
    RTTSample.X86_64.memoryImage (a.b.child .rtt) s.mem = RTTSample.X86_64.bytes := by
  have len : (RTTSample.X86_64.bytes).length = 239 := by cases os <;> rfl
  apply List.ext_getElem
  · simp [RTTSample.X86_64.memoryImage,len]
  intro i hi hj
  have hit : (sampleText a.b).Contains (a.b.child .rtt + BitVec.ofNat 64 i) :=
    offset_in z.valid (show inside (sampleText a.b) (a.b.child .rtt) 239 from
      ⟨Nat.le_refl _,Nat.le_refl _⟩) (len ▸ hj)
  simp only [RTTSample.X86_64.memoryImage,List.getElem_map,List.getElem_range]
  unfold RTTSample.relativeAddress
  rw [h.frame _ (z.fixed _ hit).notWritable,z.child i hj]

end Quic.OnAck.X86_64
