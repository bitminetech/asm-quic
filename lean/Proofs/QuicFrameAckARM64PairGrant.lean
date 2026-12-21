import Proofs.QuicFrameAckPairSetup
import Proofs.QuicFrameAckARM64SingleCall
import Expected.QuicV2ARM64Baseline

namespace Quic.FrameAck.ARM64
open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.Vget (relativeAddress Apart AlignedExtent)
open Quic.TPRead (Stores)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.FrameAck.Registered.PairCall (stack output key site loan)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Arm64.State} {wire : Wire}

def pairOS : OS → Vget.ARM64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

theorem pairProfile (os : OS) : os.profile = (pairOS os).profile := by cases os <;> rfl

structure PairReady (a : Invocation os) (s : Arm64.State) (wire : Wire) : Prop where
  frame : Framed a s
  live : s.status = .Running
  pc : s.pc = a.b.child .pair
  returning : s.readReg64 .lr = resume a.b .extra
  sp : s.sp = childSP os.profile a.b
  input : V2.ARM64.entryWire s = a.b.slot os.profile
  capacity : V2.ARM64.entryCount s = arg os.profile a.b 16
  dest : V2.ARM64.entryOut s = arg os.profile a.b 24
  size : V2.ARM64.wireExtent s = clipped .extra wire
  data : Stores s.mem.read8 (a.b.slot os.profile) (window .extra wire)

structure PairGrant (l : Load os.profile) (a : Invocation os) : Prop where
  images : PairCall.Images l a.b (fun v => a.initial.mem.canExec v 1 = true) a.initial.mem.read8
    V2.ARM64.imageBytes Vget.ARM64.imageBytes
  instructions : ∀ i : Fin V2.ARM64.words.length,
    let v := relativeAddress (a.b.child .pair) (4*i.val)
    v.toNat%4 = 0 ∧ a.initial.mem.canExec v 4 = true ∧
      a.initial.mem.read32 v = V2.ARM64.words[i.val]

theorem pairReturn (a : Invocation os) :
    resume a.b .extra = a.b.entry + BitVec.ofNat 64 (Call.extra.next os.profile) := by
  cases os <;> rfl

theorem pairAway (e : Loaded l a) :
    V2.ARM64.Away (a.b.child .pair) (resume a.b .extra) := by
  obtain ⟨x,y,z⟩ := PairCall.distances e.incoming.1 e.located e.link
  have leaf : a.b.child .pair - 57008 = a.b.child .single := by
    have diff : a.b.child .pair - a.b.child .single = 57008 := z.trans (by cases os <;> rfl)
    bv_omega
  rw [V2.ARM64.Away,leaf,pairReturn a,x,y]
  cases os <;> decide +kernel

end Quic.FrameAck.ARM64
