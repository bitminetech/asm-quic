import Reference.QuicHpMask

namespace Quic.HpMask

abbrev Address := BitVec 64

structure Region where
  address : Address
  size : Nat
  deriving DecidableEq

def Region.fits (outer inner : Region) : Prop :=
  outer.address.toNat ≤ inner.address.toNat ∧
    inner.address.toNat + inner.size ≤ outer.address.toNat + outer.size

def Region.disjoint (left right : Region) : Prop :=
  left.address.toNat + left.size ≤ right.address.toNat ∨
  right.address.toNat + right.size ≤ left.address.toNat

def Region.buffer (region : Region) : Prop :=
  region.address.toNat % 8 = 0 ∧ region.address.toNat + region.size ≤ 2^64

structure PublicEntry where
  key : Address
  sample : Address
  mask : Address
  sp : Address
  returnPC : Address
  deriving DecidableEq

inductive Profile where
  | linuxX86
  | linuxArm64
  | linuxRiscv64
  | windowsX86
  | windowsArm64
  | macosX86
  | macosArm64
  deriving DecidableEq

def Profile.wrapper : Profile → Address
  | .linuxX86 => 0x238430
  | .linuxArm64 => 0x248620
  | .linuxRiscv64 => 0x4e5d0
  | .windowsX86 => 0x140013db0
  | .windowsArm64 => 0x1400121f0
  | .macosX86 => 0x100009ac0
  | .macosArm64 => 0x100009300

def Profile.ctr : Profile → Address
  | .linuxX86 => 0x245a80
  | .linuxArm64 => 0x255a70
  | .linuxRiscv64 => 0x59b30
  | .windowsX86 => 0x140009b10
  | .windowsArm64 => 0x140009e80
  | .macosX86 => 0x100017110
  | .macosArm64 => 0x100016750

def Profile.callOffset : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 107
  | .linuxArm64 | .windowsArm64 | .macosArm64 => 108
  | .linuxRiscv64 => 72

def Profile.callSize : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 5
  | _ => 4

def Profile.frame (profile : Profile) : Nat :=
  match profile with
  | .linuxX86 | .windowsX86 | .macosX86 => 184
  | .linuxArm64 | .windowsArm64 | .macosArm64 => 192
  | .linuxRiscv64 => 208

def Profile.ctrStack : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 1432
  | .linuxArm64 | .windowsArm64 | .macosArm64 => 1424
  | .linuxRiscv64 => 1488

def Profile.stackAbove : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 8
  | _ => 0

def Profile.listOffset : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 32
  | .linuxRiscv64 => 112
  | _ => 0

def Profile.scratch (profile : Profile) (entry : PublicEntry) : Address :=
  entry.sp - BitVec.ofNat 64 (profile.frame - profile.listOffset)

def Profile.stack (profile : Profile) (entry : PublicEntry) : Region :=
  ⟨entry.sp - BitVec.ofNat 64 (profile.frame + profile.ctrStack),
    profile.frame + profile.ctrStack + profile.stackAbove⟩

/-- Public placement for this invocation. Mappings, memory permissions, lifetime,
CPU features and absence of concurrent interference belong to the deployment. -/
structure EntryLayout (profile : Profile) (entry : PublicEntry) : Prop where
  key : Region.buffer ⟨entry.key, 16⟩
  sample : Region.buffer ⟨entry.sample, 16⟩
  mask : Region.buffer ⟨entry.mask, 16⟩
  lower : profile.frame + profile.ctrStack ≤ entry.sp.toNat
  upper : entry.sp.toNat + profile.stackAbove ≤ 2^64
  aligned : entry.sp.toNat % 16 = profile.stackAbove
  inputs : (profile.stack entry).disjoint ⟨entry.key, 16⟩ ∧
    (profile.stack entry).disjoint ⟨entry.sample, 16⟩
  output : (profile.stack entry).disjoint ⟨entry.mask, 16⟩
  separated : Region.disjoint ⟨entry.mask, 16⟩ ⟨entry.key, 16⟩ ∧
    Region.disjoint ⟨entry.mask, 16⟩ ⟨entry.sample, 16⟩

structure CtrCall where
  target : Address
  resume : Address
  key : Region
  counter : Region
  input : Region
  output : Region
  inputSize : Nat
  inputOffset : Nat
  count : Nat
  outputSize : Nat
  deriving DecidableEq

def Profile.call (profile : Profile) (slide : Address) (entry : PublicEntry) : CtrCall :=
  let scratch := profile.scratch entry
  ⟨slide + profile.ctr,
    slide + profile.wrapper + BitVec.ofNat 64 (profile.callOffset + profile.callSize),
    ⟨entry.key, 16⟩, ⟨scratch + 80, 16⟩, ⟨scratch, 40⟩, ⟨scratch + 40, 40⟩, 40, 24, 16, 40⟩

def CtrCall.sufficient (call : CtrCall) : Prop :=
  call.inputSize = call.input.size ∧ call.inputOffset = 24 ∧ call.count = 16 ∧
    call.inputOffset + call.count = call.inputSize ∧
    call.outputSize = call.output.size ∧ 24 + call.count ≤ call.outputSize

def CtrCall.wellFormed (call : CtrCall) : Prop :=
  call.sufficient ∧ call.key.buffer ∧ call.counter.buffer ∧ call.input.buffer ∧ call.output.buffer ∧
    call.output.disjoint call.key ∧ call.output.disjoint call.counter ∧ call.output.disjoint call.input

end Quic.HpMask
