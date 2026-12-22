import Expected.QuicReseedMemory
import Expected.QuicTlsHashARM64Native
import Expected.QuicHeapFreeARM64

namespace Quic.Reseed.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}

def shaPC (base delta : Address) := base + 96 + delta
def key (s : State) := s.readReg64 (.gpr 27) + 224
def entropy (s : State) := s.readReg64 .x0
def block (s : State) := s.sp - 192
def saved (s : State) := s.sp - 96
def free (s : State) (p : Address) := p.toNat < s.sp.toNat - 608 ∨ s.sp.toNat ≤ p.toNat
def separate (s : State) (p : Address) := p.toNat < (key s).toNat ∨ (key s).toNat + 32 ≤ p.toNat

def words (delta : Address) : List (BitVec 32) :=
  (Registered.armSites.map fun i =>
    Registered.armImage[i + 3]!.toBitVec ++ Registered.armImage[i + 2]!.toBitVec ++
      Registered.armImage[i + 1]!.toBitVec ++ Registered.armImage[i]!.toBitVec).set 24
    (0x94000000 ||| ((delta >>> 2).setWidth 32 &&& 0x03ffffff))

def wrapper (base delta : Address) : Program := Program.ofWords base (words delta) [] noSyscalls
def HasImage (base delta : Address) (m : Memory) : Prop :=
  ∀ i : Fin (words delta).length,
    let pc := offset base (4 * i.val)
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = (words delta)[i.val]

def slotAddr (a : Address) (i : Nat) := offset a (8 * i)

structure Entry (base delta : Address) (s : State) : Prop where
  pc : s.pc = base
  running : s.status = .Running
  aligned : s.spAligned = true
  room : 608 ≤ s.sp.toNat
  stateEnd : (s.readReg64 (.gpr 27)).toNat + 256 ≤ 2^64
  keyEnd : (key s).toNat + 32 ≤ 2^64
  keyAligned : (key s).toNat % 8 = 0
  entropyEnd : (entropy s).toNat + 32 ≤ 2^64
  entropyAligned : (entropy s).toNat % 8 = 0
  keyFree : ∀ i < 32, free s (offset (key s) i)
  entropyFree : ∀ i < 32, free s (offset (entropy s) i) ∧ separate s (offset (entropy s) i)
  codeEnd : base.toNat + 132 ≤ 2^64
  code : HasImage base delta s.mem
  codeFree : ∀ i < 132, free s (offset base i) ∧ separate s (offset base i)
  target : delta = 74864 ∨ delta = -33488
  shaExtent : (shaPC base delta).toNat + 896 ≤ 2^64
  shaLoaded : (Crypto.ARM64.Imported.program (shaPC base delta)).CodeLoaded s.mem
  shaFree : ∀ p, Native.inside p (shaPC base delta) 896 → free s p ∧ separate s p
  saveW : ∀ i < 12, s.mem.canWrite (slotAddr (saved s) i) 8 = true
  saveR : ∀ i < 12, s.mem.canRead (slotAddr (saved s) i) 8 = true
  stageW : ∀ i < 11, s.mem.canWrite (slotAddr (block s) i) 8 = true
  keyR : ∀ i < 4, s.mem.canRead (slotAddr (key s) i) 8 = true
  entropyR : ∀ i < 4, s.mem.canRead (slotAddr (entropy s) i) 8 = true
  inputRead : ∀ p, Native.inside p (block s) 88 → s.mem.canRead p 1 = true
  stackRead : ∀ p, Native.inside p (s.sp-608) 416 → s.mem.canRead p 1 = true
  stackWrite : ∀ p, Native.inside p (s.sp-608) 416 → s.mem.canWrite p 1 = true
  outputWrite : ∀ p, Native.inside p (key s) 32 → s.mem.canWrite p 1 = true

def Public (s t : State) :=
  s.sp = t.sp ∧ s.readReg64 (.gpr 27) = t.readReg64 (.gpr 27) ∧
    entropy s = entropy t ∧ s.readReg64 .lr = t.readReg64 .lr

def observe (s : State) (k : Nat) : Event :=
  ⟨s.pc,4,match k with
    | 9 => [(.write,s.sp,8)]
    | 11 => [(.write,s.sp+8,8)]
    | 13 => [(.write,s.sp+16,8)]
    | 14 => [(.read,key s,16)]
    | 15 => [(.write,s.sp+24,16)]
    | 16 => [(.read,key s+16,16)]
    | 17 => [(.write,s.sp+40,16)]
    | 18 => [(.read,entropy s,16)]
    | 19 => [(.write,s.sp+56,16)]
    | 20 => [(.read,entropy s+16,16)]
    | 21 => [(.write,s.sp+72,16)]
    | _ => []⟩

inductive Path (base delta : Address) : State → List Event → State → Prop
  | done (s) : Path base delta s [] s
  | next {k : Nat} {i : Instr} {s t : State} {tail}
      (site : 7 ≤ k ∧ k ≤ 25) (pc : s.pc = offset base (4*k)) (live : s.status = .Running)
      (fetched : (wrapper base delta).fetchMem s.mem s.pc = some i)
      (rest : Path base delta ((wrapper base delta).evalInst i s) tail t) :
      Path base delta s (observe s k :: tail) t

end Quic.Reseed.ARM64
