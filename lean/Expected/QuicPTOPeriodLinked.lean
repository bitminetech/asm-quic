import Requirements.QuicPTOPeriod

namespace Quic.PTOPeriod.Linked

inductive Profile where
  | linuxX86 | macosX86 | windowsX86 | linuxArm | macosArm | windowsArm | linuxRV
  deriving DecidableEq

/-- File-backed entry addresses in the independently checked 8f19aa2 runners. -/
def entry : Profile → Word
  | .linuxX86 => 0x23eb70
  | .macosX86 => 0x1000101c0
  | .windowsX86 => 0x14001a4b0
  | .linuxArm => 0x24e820
  | .macosArm => 0x10000f500
  | .windowsArm => 0x1400183f0
  | .linuxRV => 0x53780

/-- Close, idle, key phase, both loss-timer scheduling calls, loss-timer firing. -/
def calls : Profile → List Word
  | .linuxX86 => [0x23ecd0, 0x23eebd, 0x2450a3, 0x23fbeb, 0x23fc55, 0x23fd41]
  | .macosX86 => [0x100010320, 0x10001050d, 0x1000166f3, 0x10001123b, 0x1000112a5, 0x100011391]
  | .windowsX86 => [0x14001a610, 0x14001a7fd, 0x1400209e3, 0x14001b52b, 0x14001b595, 0x14001b681]
  | .linuxArm => [0x24e9d4, 0x24ebc0, 0x2550c8, 0x24f950, 0x24f9c0, 0x24fac8]
  | .macosArm => [0x10000f6b4, 0x10000f8a0, 0x100015da8, 0x100010630, 0x1000106a0, 0x1000107a8]
  | .windowsArm => [0x1400185a4, 0x140018790, 0x14001ec98, 0x140019520, 0x140019590, 0x140019698]
  | .linuxRV => [0x538fe, 0x53ac2, 0x58f0e, 0x5470a, 0x5475a, 0x54826]

def callLength : Profile → Word
  | .linuxX86 | .macosX86 | .windowsX86 => 5
  | _ => 4

def pageSize : Profile → Nat
  | .macosArm => 16384
  | _ => 4096

def fixed : Profile → Bool
  | .linuxX86 | .linuxArm | .linuxRV => true
  | _ => false

/-- A live loader supplies a common slide for the checked caller and leaf. -/
structure Invocation (p : Profile) where
  fileCall : Word
  site : fileCall ∈ calls p
  slide : Word
  aligned : slide.toNat % pageSize p = 0
  fixedELF : fixed p = true → slide = 0
  entryNoWrap : (entry p + slide).toNat = ((entry p).toNat : Int) + slide.toInt
  callNoWrap : (fileCall + slide).toNat = (fileCall.toNat : Int) + slide.toInt

def Invocation.actualEntry (c : Invocation p) : Word := entry p + c.slide
def Invocation.actualCall (c : Invocation p) : Word := c.fileCall + c.slide
def Invocation.continuation (c : Invocation p) : Word := c.actualCall + callLength p

/-- The pinned linked checker establishes this displacement from the six call encodings. -/
def Invocation.displacement (c : Invocation p) : Word := entry p - c.fileCall

def LoadPreserved (p : Profile) : Prop :=
  ∀ c : Invocation p, c.actualCall + c.displacement = c.actualEntry

end Quic.PTOPeriod.Linked
