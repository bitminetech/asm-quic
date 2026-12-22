import Expected.QuicCopyARM64
import Expected.QuicRandomMemory
import Expected.QuicTlsHashARM64Native
import Expected.QuicHeapFreeARM64

namespace Quic.Random.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}

def shaPC (base delta : Address) := base + 108 + delta
def key (s : State) := s.readReg64 (.gpr 27) + 224
abbrev reg := Quic.HeapFree.ARM64.reg
def copyPC (base : Address) := base+164-868
def dst (s : State) := reg s 0
def size (s : State) := (reg s 1).toNat
def counter (s : State) := key s + 32
def buf (s : State) := s.sp - 208
def digestPtr (s : State) := buf s + 64
def stack (s : State) := s.sp - 112
def free (s : State) (p : Address) := p.toNat < s.sp.toNat - 624 ∨ s.sp.toNat ≤ p.toNat
def other (s : State) (p : Address) := p.toNat < (counter s).toNat ∨ (counter s).toNat + 8 ≤ p.toNat
def away (s : State) (p : Address) := p.toNat < (dst s).toNat ∨ (dst s).toNat + size s ≤ p.toNat
def clearAt (s : State) (p : Address) := free s p ∧ other s p ∧ away s p

def words (delta : Address) : List (BitVec 32) :=
  (Registered.armSites.map fun i =>
    Registered.armImage[i + 3]!.toBitVec ++ Registered.armImage[i + 2]!.toBitVec ++
      Registered.armImage[i + 1]!.toBitVec ++ Registered.armImage[i]!.toBitVec).set 27
    (0x94000000 ||| ((delta >>> 2).setWidth 32 &&& 0x03ffffff))

def wrapper (base delta : Address) : Program := Program.ofWords base (words delta) [] noSyscalls
def HasImage (base delta : Address) (m : Memory) : Prop :=
  ∀ i : Fin (words delta).length,
    let pc := offset base (4 * i.val)
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = (words delta)[i.val]

def slotAddr (a : Address) (i : Nat) := offset a (8 * i)

structure Entry (base delta : Address) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  aligned : s.spAligned = true
  room : 624 ≤ s.sp.toNat
  stateEnd : (s.readReg64 (.gpr 27)).toNat + 264 ≤ 2^64
  keyEnd : (key s).toNat + 40 ≤ 2^64
  keyAligned : (key s).toNat % 8 = 0
  dstEnd : (dst s).toNat + size s ≤ 2^64
  keyFree : ∀ p, Native.inside p (key s) 40 → free s p ∧ away s p
  dstFree : ∀ p, Native.inside p (dst s) (size s) → free s p
  codeEnd : base.toNat + 264 ≤ 2^64
  code : HasImage base delta s.mem
  codeFree : ∀ i < 264, clearAt s (offset base i)
  target : delta = 75124 ∨ delta = -33228
  shaExtent : (shaPC base delta).toNat + 896 ≤ 2^64
  shaLoaded : (Crypto.ARM64.Imported.program (shaPC base delta)).CodeLoaded s.mem
  shaFree : ∀ p, Native.inside p (shaPC base delta) 896 → clearAt s p
  copyExtent : (copyPC base).toNat + 56 ≤ 2^64
  copyLoaded : Quic.Copy.ARM64.HasImage (copyPC base) s.mem
  copyFree : ∀ i < 56, clearAt s (offset (copyPC base) i)
  writeStack : ∀ i < 14, s.mem.canWrite (slotAddr (stack s) i) 8 = true
  readStack : ∀ i < 14, s.mem.canRead (slotAddr (stack s) i) 8 = true
  stageW : ∀ i < 8, s.mem.canWrite (slotAddr (buf s) i) 8 = true
  keyR : ∀ i < 5, s.mem.canRead (slotAddr (key s) i) 8 = true
  ctrW : s.mem.canWrite (counter s) 8 = true
  inputRead : ∀ p, Native.inside p (buf s) 64 → s.mem.canRead p 1 = true
  stackRead : ∀ p, Native.inside p (s.sp-624) 416 → s.mem.canRead p 1 = true
  stackWrite : ∀ p, Native.inside p (s.sp-624) 416 → s.mem.canWrite p 1 = true
  outputWrite : ∀ p, Native.inside p (digestPtr s) 32 → s.mem.canWrite p 1 = true
  outputRead : ∀ i k, i+k ≤ 32 → s.mem.canRead (offset (digestPtr s) i) k = true
  dstWrite : ∀ i k, i+k ≤ size s → s.mem.canWrite (offset (dst s) i) k = true

def Public (s t : State) :=
  s.sp = t.sp ∧ key s = key t ∧ dst s = dst t ∧ size s = size t ∧ reg s 30 = reg t 30

def observe (base : Address) (k : Nat) (s : State) : Event :=
  ⟨offset base (4*k),4,match k with
    | 0 => [(.write, s.sp - 112, 16)]
    | 2 => [(.write, s.sp + 16, 16)]
    | 3 => [(.write, s.sp + 32, 16)]
    | 4 => [(.write, s.sp + 48, 16)]
    | 5 => [(.write, s.sp + 64, 16)]
    | 6 => [(.write, s.sp + 80, 16)]
    | 12 => [(.write,s.sp,8)]
    | 14 => [(.write,s.sp+8,8)]
    | 16 => [(.write,s.sp+16,8)]
    | 17 => [(.read,key s,16)]
    | 18 => [(.write,s.sp+24,16)]
    | 19 => [(.read,key s+16,16)]
    | 20 => [(.write,s.sp+40,16)]
    | 21 => [(.read,counter s,8)]
    | 22 => [(.write,s.sp+56,8)]
    | 24 => [(.write,counter s,8)]
    | 34 => [(.write, s.sp + 192, 8)]
    | 36 => [(.write, s.sp + 200, 8)]
    | 42 => [(.read, s.sp + 200, 8)]
    | 44 => [(.read, s.sp + 192, 8)]
    | 47 => [(.read, reg s 1, 8)]
    | 48 => [(.write, reg s 0, 8)]
    | 52 => [(.read, reg s 1, 1)]
    | 53 => [(.write, reg s 0, 1)]
    | 59 => [(.read, s.sp + 80, 16)]
    | 60 => [(.read, s.sp + 64, 16)]
    | 61 => [(.read, s.sp + 48, 16)]
    | 62 => [(.read, s.sp + 32, 16)]
    | 63 => [(.read, s.sp + 16, 16)]
    | 64 => [(.read, s.sp, 16)]
    | _ => []⟩

inductive Path (base delta : Address) : State → List Event → State → Prop
  | done (s) : Path base delta s [] s
  | next {k : Nat} {i : Instr} {s t : State} {tail}
      (site : k < 66) (pc : s.pc = offset base (4*k)) (live : s.status = .Running)
      (fetched : (wrapper base delta).fetchMem s.mem s.pc = some i)
      (rest : Path base delta ((wrapper base delta).evalInst i s) tail t) :
      Path base delta s (observe base k s :: tail) t

end Quic.Random.ARM64
