import Models.QuicV2ARM64

namespace Quic.V2.ARM64
open Arm64

def stagedPointer (s : State) : Word := s.readReg64 (.gpr 4)

structure SecondCallEntry (base : Word) (s : State) : Prop where
  pc : s.pc = base + 128
  running : s.status = .Running
  image : ∀ i : Fin words.length,
    let p := base + BitVec.ofNat 64 (4 * i.val)
    p.toNat % 4 = 0 ∧ s.mem.canExec p 4 = true ∧ s.mem.read32 p = words[i.val]

def secondCallTrace (base : Word) : List Quic.Vget.TraceEvent :=
  [(base + 128, none, none), (base + 132, none, none),
   (base + 136, none, none), (base + 140, none, none)]

def SecondCallExpected : Prop :=
  ∀ (base : Word) (s : State), SecondCallEntry base s →
    ∃ q, platform q = platform s ∧ Quic.Vget.ARM64.Fetched (program base) s (secondCallTrace base) q ∧
      q.pc = base - 57008 ∧ q.status = .Running ∧ q.mem = s.mem ∧ q.sp = s.sp ∧
      q.readReg64 .lr = base + 144 ∧
      q.readReg64 (.gpr 0) = stagedPointer s ∧
      q.readReg64 (.gpr 1) = stagedPointer s + 8 ∧
      q.readReg64 (.gpr 2) = stagedPointer s + 16 ∧
      (∀ r : BitVec 5, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 30 →
        q.readReg64 (.gpr r) = s.readReg64 (.gpr r))

def stagedCount (s : State) : Word := s.mem.read64 (stagedPointer s + 8)

structure SecondLeafEntry (base : Word) (s : State) : Prop extends SecondCallEntry base s where
  leafImage : Quic.Vget.ARM64.HasImage (base - 57008) s.mem
  leafCode : (Quic.Baseline.Region.mk (base - 57008) Quic.Vget.ARM64.imageBytes.length).Valid
  stackAligned : s.sp.toNat % 16 = 0
  linkAligned : (base + 144).toNat % 4 = 0
  wire : Quic.Vget.AlignedExtent (stagedPointer s) (stagedCount s).toNat
  count : Quic.Vget.AlignedExtent (stagedPointer s + 8) 8
  scratch : Quic.Vget.AlignedExtent (stagedPointer s + 16) 16
  separateCode : Quic.Vget.Apart (stagedPointer s + 16) 16 (base - 57008) Quic.Vget.ARM64.imageBytes.length
  separateWire : Quic.Vget.Apart (stagedPointer s + 16) 16 (stagedPointer s) (stagedCount s).toNat
  separateCount : Quic.Vget.Apart (stagedPointer s + 16) 16 (stagedPointer s + 8) 8
  readCount : s.mem.canRead (stagedPointer s + 8) 8 = true
  wireReadable : ∀ i, i < min (stagedCount s).toNat 8 →
    s.mem.canRead (Quic.Vget.relativeAddress (stagedPointer s) i) 1 = true
  writeWidth : s.mem.canWrite (stagedPointer s + 16) 8 = true
  writeValue : s.mem.canWrite (Quic.Vget.relativeAddress (stagedPointer s + 16) 8) 8 = true

def SecondLeafExpected : Prop :=
  ∀ (base : Word) (s : State), SecondLeafEntry base s →
    ∃ q t, platform t = platform s ∧ Quic.Vget.ARM64.Entry (base - 57008) q ∧
      Quic.Vget.ARM64.Fetched (program base) s (secondCallTrace base) q ∧
      Quic.Vget.ARM64.Fetched (Quic.Vget.ARM64.program (base - 57008)) q
        (Quic.Vget.ARM64.expectedTrace (base - 57008) q) t ∧
      q.mem = s.mem ∧ q.readReg64 .lr = base + 144 ∧
      Quic.Vget.ARM64.input q = stagedPointer s ∧ Quic.Vget.ARM64.availablePtr q = stagedPointer s + 8 ∧
      Quic.Vget.ARM64.output q = stagedPointer s + 16 ∧
      Quic.Vget.ARM64.Fetched (program base) s
      (secondCallTrace base ++ Quic.Vget.ARM64.expectedTrace (base - 57008) q) t ∧
      t.pc = base + 144 ∧ t.status = .Running ∧ t.sp = s.sp ∧
      t.readReg64 (.gpr 0) = Quic.Vget.statusWord (stagedCount s) s.mem.read8 (stagedPointer s) ∧
      t.mem = Quic.Vget.writeReference (stagedCount s) s.mem.read8 (stagedPointer s)
        s.mem (fun width value =>
          (s.mem.write64 (stagedPointer s + 16) width).write64
            (Quic.Vget.relativeAddress (stagedPointer s + 16) 8) value) ∧
      (∀ r : BitVec 5, 8 ≤ r.toNat → r ≠ 30 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r))

end Quic.V2.ARM64
