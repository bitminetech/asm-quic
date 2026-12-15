import Requirements.QuicVgetARM64

namespace Quic.V2.ARM64
open Arm64

abbrev Word := BitVec 64

/-- The pair-reader body sealed from the current seven-profile runner set. -/
def words : List (BitVec 32) :=
  [0xa9b77bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xa9046bf9, 0xa90573fb,
   0xaa0003f3, 0xf9400034, 0x8b140274, 0xaa0203f5, 0x9101c3e2, 0x97ffc848, 0xb50004a0,
   0xa9475be9, 0x8b090260, 0xaa1403e1, 0xeb01001f, 0x540002e2, 0xf90043e0, 0xcb000023,
   0xf100207f, 0xd2800104, 0x9a849063, 0xf90037e3, 0x910183e4, 0xd2800005, 0x38656806,
   0x38256886, 0x910004a5, 0xeb0300bf, 0x54ffff83, 0xaa0403e0, 0x91002081, 0x91004082,
   0x97ffc831, 0xb50000a0, 0xa94707e2, 0xf94043e0, 0x8b020000, 0x14000003, 0xd2800000,
   0xd2800001, 0xb40000c0, 0xcb130009, 0xa90006b6, 0xf9000aa9, 0xd2800000, 0x14000002,
   0xd2800040, 0xa94573fb, 0xa9446bf9, 0xa94363f7, 0xa9425bf5, 0xa94153f3, 0xa8c97bfd,
   0xd65f03c0]

def program (base : Word) : Program := Program.ofWords base words [] noSyscalls

def platform (s : State) : State × Word :=
  ({ Quic.Vget.ARM64.ambient s with sp := 0 },s.readReg64 (.gpr 18))

def firstCallSites : List Nat := [28, 32, 36, 40, 44, 48]

def firstCallTrace (base : Word) (s : State) : List Quic.Vget.TraceEvent :=
  firstCallSites.map fun off =>
    (base + BitVec.ofNat 64 off,
      if off = 32 then some (s.readReg64 (.gpr 1), 8) else none, none)

/-- Boundary immediately after the pair reader's frame has been saved. -/
structure FirstCallEntry (base : Word) (s : State) : Prop where
  pc : s.pc = base + 28
  running : s.status = .Running
  image : ∀ i : Fin words.length,
    let p := base + BitVec.ofNat 64 (4 * i.val)
    p.toNat % 4 = 0 ∧ s.mem.canExec p 4 = true ∧ s.mem.read32 p = words[i.val]
  countReadable : s.mem.canRead (s.readReg64 (.gpr 1)) 8 = true

def FirstCallExpected : Prop :=
  ∀ (base : Word) (s : State), FirstCallEntry base s →
    ∃ q, platform q = platform s ∧ Quic.Vget.ARM64.Fetched (program base) s (firstCallTrace base s) q ∧
      q.pc = base - 57008 ∧ q.status = .Running ∧ q.mem = s.mem ∧ q.sp = s.sp ∧
      q.readReg64 .lr = base + 52 ∧
      q.readReg64 (.gpr 0) = s.readReg64 (.gpr 0) ∧
      q.readReg64 (.gpr 1) = s.readReg64 (.gpr 1) ∧
      q.readReg64 (.gpr 2) = s.sp + 112 ∧
      q.readReg64 (.gpr 19) = s.readReg64 (.gpr 0) ∧
      q.readReg64 (.gpr 20) = s.readReg64 (.gpr 0) + s.mem.read64 (s.readReg64 (.gpr 1)) ∧
      q.readReg64 (.gpr 21) = s.readReg64 (.gpr 2)

/-- Proof premises for the first checked leaf call. The image of the leaf
and private result permissions are established in the caller's frame. -/
structure FirstLeafEntry (base : Word) (s : State) : Prop extends FirstCallEntry base s where
  leafImage : Quic.Vget.ARM64.HasImage (base - 57008) s.mem
  leafCode : (Quic.Baseline.Region.mk (base - 57008) Quic.Vget.ARM64.imageBytes.length).Valid
  stackAligned : s.sp.toNat % 16 = 0
  linkAligned : (base + 52).toNat % 4 = 0
  wire : Quic.Vget.AlignedExtent (s.readReg64 (.gpr 0)) (s.mem.read64 (s.readReg64 (.gpr 1))).toNat
  count : Quic.Vget.AlignedExtent (s.readReg64 (.gpr 1)) 8
  scratch : Quic.Vget.AlignedExtent (s.sp + 112) 16
  separateCode : Quic.Vget.Apart (s.sp + 112) 16 (base - 57008) Quic.Vget.ARM64.imageBytes.length
  separateWire : Quic.Vget.Apart (s.sp + 112) 16 (s.readReg64 (.gpr 0))
    (s.mem.read64 (s.readReg64 (.gpr 1))).toNat
  separateCount : Quic.Vget.Apart (s.sp + 112) 16 (s.readReg64 (.gpr 1)) 8
  wireReadable : ∀ i, i < min (s.mem.read64 (s.readReg64 (.gpr 1))).toNat 8 →
    s.mem.canRead (Quic.Vget.relativeAddress (s.readReg64 (.gpr 0)) i) 1 = true
  writeWidth : s.mem.canWrite (s.sp + 112) 8 = true
  writeValue : s.mem.canWrite (Quic.Vget.relativeAddress (s.sp + 112) 8) 8 = true

def FirstLeafExpected : Prop :=
  ∀ (base : Word) (s : State), FirstLeafEntry base s →
    ∃ q t, platform t = platform s ∧ Quic.Vget.ARM64.Entry (base - 57008) q ∧
      Quic.Vget.ARM64.Fetched (program base) s (firstCallTrace base s) q ∧
      Quic.Vget.ARM64.Fetched (Quic.Vget.ARM64.program (base - 57008)) q
        (Quic.Vget.ARM64.expectedTrace (base - 57008) q) t ∧
      q.mem = s.mem ∧ q.readReg64 .lr = base + 52 ∧
      Quic.Vget.ARM64.input q = s.readReg64 (.gpr 0) ∧ Quic.Vget.ARM64.availablePtr q = s.readReg64 (.gpr 1) ∧
      Quic.Vget.ARM64.output q = s.sp + 112 ∧
      Quic.Vget.ARM64.Fetched (program base) s
      (firstCallTrace base s ++ Quic.Vget.ARM64.expectedTrace (base - 57008) q) t ∧
      t.pc = base + 52 ∧ t.status = .Running ∧ t.sp = s.sp ∧
      t.readReg64 (.gpr 0) = Quic.Vget.statusWord
        (s.mem.read64 (s.readReg64 (.gpr 1))) s.mem.read8 (s.readReg64 (.gpr 0)) ∧
      t.mem = Quic.Vget.writeReference
        (s.mem.read64 (s.readReg64 (.gpr 1))) s.mem.read8 (s.readReg64 (.gpr 0))
        s.mem (fun width value =>
          (s.mem.write64 (s.sp + 112) width).write64
            (Quic.Vget.relativeAddress (s.sp + 112) 8) value) ∧
      t.readReg64 (.gpr 19) = s.readReg64 (.gpr 0) ∧
      t.readReg64 (.gpr 20) = s.readReg64 (.gpr 0) + s.mem.read64 (s.readReg64 (.gpr 1)) ∧
      t.readReg64 (.gpr 21) = s.readReg64 (.gpr 2)

end Quic.V2.ARM64
