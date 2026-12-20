import Expected.QuicStreamFrameARM64GateCall

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Access)
open Arm64
open MayElicit.ARM64Frame

variable {os : OS}

def gateGrant (m : Memory) : Access → Address → Prop
  | .fetch => fun v => m.canExec v 1 = true
  | .read => fun v => m.canRead v 1 = true
  | .write => fun v => m.canWrite v 1 = true

structure GateCode (base target : Address) (m : Memory) : Prop where
  image : ∀ i : Nat, i < 38 →
    let pc := base + BitVec.ofNat 64 (4 * i)
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = MayElicit.ARM64Frame.words[i]!
  ringImage : Quic.RingFree.ARM64.HasImage target m

structure GateImage (a : Invocation os) (ring : Load os.profile) : Prop where
  binding : GateLoad a.caller ring a.b
  fetch : ∀ i ∈ [MayElicit.Resources.Area.gate,.ring],
    ∀ v, (gateRegion os.profile a.b ring i).Contains v → a.initial.mem.canExec v 1 = true
  code : ∀ m : Memory, (∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
    bytes m v.toNat = bytes a.initial.mem v.toNat) → (∀ v, m.perm v = a.initial.mem.perm v) →
    GateCode (a.b.child .admission) ring.actualEntry m

end Quic.StreamFrame.ARM64
