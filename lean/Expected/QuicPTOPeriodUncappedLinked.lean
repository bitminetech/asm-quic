import Requirements.QuicPTOPeriodUncapped

namespace Quic.PTOPeriodUncapped.Linked

inductive Profile where
  | linuxX86 | macosX86 | windowsX86 | linuxArm | macosArm | windowsArm | linuxRV
  deriving DecidableEq

/-- File-backed entry addresses in the independently checked a3a2ce1 runners. -/
def entry : Profile → Word
  | .linuxX86 => 0x23ff50
  | .macosX86 => 0x1000116a0
  | .windowsX86 => 0x14001b990
  | .linuxArm => 0x250450
  | .macosArm => 0x100011230
  | .windowsArm => 0x14001a120
  | .linuxRV => 0x54f70

/-- Close, idle, key phase, both loss-timer scheduling calls, loss-timer firing. -/
def calls : Profile → List Word
  | .linuxX86 => [0x2400ab, 0x2402ad, 0x247453, 0x241114, 0x241194, 0x2412c6]
  | .macosX86 => [0x1000117fb, 0x1000119fd, 0x100018ba3, 0x100012864, 0x1000128e4, 0x100012a16]
  | .windowsX86 => [0x14001baeb, 0x14001bced, 0x140022e93, 0x14001cb54, 0x14001cbd4, 0x14001cd06]
  | .linuxArm => [0x2505f0, 0x2507d0, 0x257d18, 0x251654, 0x2516d8, 0x25181c]
  | .macosArm => [0x1000113d0, 0x1000115b0, 0x100018af8, 0x100012434, 0x1000124b8, 0x1000125fc]
  | .windowsArm => [0x14001a2c0, 0x14001a4a0, 0x1400219e8, 0x14001b324, 0x14001b3a8, 0x14001b4ec]
  | .linuxRV => [0x550d8, 0x55292, 0x5b77e, 0x55f30, 0x55f92, 0x5607a]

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

end Quic.PTOPeriodUncapped.Linked
