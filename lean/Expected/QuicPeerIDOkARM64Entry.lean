import Expected.QuicBytesIsARM64Call
import Expected.QuicCopyARM64
import Expected.QuicPeerIDOkMemory
import Expected.QuicTlsHashARM64Native
import Expected.QuicHeapFreeARM64

namespace Quic.PeerIDOk.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}

def shaPC (base delta : Address) := base + 316 + delta
abbrev reg := Quic.HeapFree.ARM64.reg
def copyPC (base : Address) := base - 10496
def comparePC (base : Address) := base - 2176
def equalPC (base : Address) := comparePC base - 8208
def tls (s : State) := reg s 20
def host (s : State) := tls s + 320
def expected (s : State) := tls s + 656
def size (s : State) := (s.mem.read64 (tls s + 312)).toNat
def extent (s : State) := (s.mem.read64 (tls s + 648)).toNat
def buf (s : State) := s.sp - 352
def digestPtr (s : State) := buf s + 160
def stack (s : State) := s.sp - 144
def free (s : State) (p : Address) := p.toNat < s.sp.toNat - 768 ∨ s.sp.toNat ≤ p.toNat

def words (delta : Address) : List (BitVec 32) :=
  (Registered.armSites.map fun i =>
    Registered.armImage[i + 3]!.toBitVec ++ Registered.armImage[i + 2]!.toBitVec ++
      Registered.armImage[i + 1]!.toBitVec ++ Registered.armImage[i]!.toBitVec).set 79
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
  room : 768 ≤ s.sp.toNat
  tlsEnd : (tls s).toNat + 704 ≤ 2^64
  tlsAligned : (tls s).toNat % 8 = 0
  hostBound : size s ≤ 128
  idBound : extent s ≤ 48
  tlsFree : ∀ p, Native.inside p (tls s) 704 → free s p
  tlsRead : ∀ i k, i+k ≤ 704 → s.mem.canRead (offset (tls s) i) k = true
  codeEnd : base.toNat + 396 ≤ 2^64
  code : HasImage base delta s.mem
  codeFree : ∀ i < 396, free s (offset base i)
  target : delta = 65124 ∨ delta = -43228
  shaExtent : (shaPC base delta).toNat + 896 ≤ 2^64
  shaLoaded : (Crypto.ARM64.Imported.program (shaPC base delta)).CodeLoaded s.mem
  shaFree : ∀ p, Native.inside p (shaPC base delta) 896 → free s p
  copyExtent : (copyPC base).toNat + 56 ≤ 2^64
  copyLoaded : Quic.Copy.ARM64.HasImage (copyPC base) s.mem
  copyFree : ∀ i < 56, free s (offset (copyPC base) i)
  compareLoaded : Quic.BytesIs.ARM64.HasImage (comparePC base) Quic.BytesIs.ARM64.jumpWord s.mem
  compareFree : ∀ i < 48, free s (offset (comparePC base) i)
  equalLoaded : Quic.Equal.ARM64.HasImage (equalPC base) s.mem
  equalFree : ∀ i < 68, free s (offset (equalPC base) i)
  stackRead : ∀ i k, i+k ≤ 768 → s.mem.canRead (offset (s.sp-768) i) k = true
  stackWrite : ∀ i k, i+k ≤ 768 → s.mem.canWrite (offset (s.sp-768) i) k = true

def Public (s t : State) :=
  s.sp = t.sp ∧ tls s = tls t ∧ size s = size t ∧ extent s = extent t ∧ reg s 30 = reg t 30

def observe (base : Address) (k : Nat) (s : State) : Event :=
  ⟨offset base (4*k),4,match k with
    | 0 => [(.write, s.sp - 144, 16)]
    | 2 => [(.write, s.sp + 16, 16)]
    | 3 => [(.write, s.sp + 32, 16)]
    | 4 => [(.write, s.sp + 48, 16)]
    | 5 => [(.write, s.sp + 64, 16)]
    | 6 => [(.write, s.sp + 80, 16)]
    | 8 => [(.read, reg s 20 + 312, 8)]
    | 11 => [(.write, s.sp + 158, 1)]
    | 12 => [(.write, s.sp + 159, 1)]
    | 16 => [(.write, s.sp + 304, 8)]
    | 18 => [(.write, s.sp + 312, 8)]
    | 24 => [(.read, s.sp + 312, 8)]
    | 26 => [(.read, s.sp + 304, 8)]
    | 29 => [(.read, reg s 1, 8)]
    | 30 => [(.write, reg s 0, 8)]
    | 34 => [(.read, reg s 1, 1)]
    | 35 => [(.write, reg s 0, 1)]
    | 40 => [(.write, s.sp + 16, 8)]
    | 45 => [(.write, s.sp, 8)]
    | 47 => [(.write, s.sp + 8, 8)]
    | 51 => [(.write, s.sp + 304, 8)]
    | 53 => [(.write, s.sp + 312, 8)]
    | 59 => [(.read, s.sp + 312, 8)]
    | 61 => [(.read, s.sp + 304, 8)]
    | 64 => [(.read, reg s 1, 8)]
    | 65 => [(.write, reg s 0, 8)]
    | 69 => [(.read, reg s 1, 1)]
    | 70 => [(.write, reg s 0, 1)]
    | 74 => [(.write, s.sp + 158, 1)]
    | 76 => [(.write, s.sp + 159, 1)]
    | 84 => [(.read, reg s 20 + 648, 8)]
    | 85 => [(.write, s.sp + 320, 16)]
    | 90 => [(.read, s.sp + 336, 8)]
    | 92 => [(.read, s.sp + 80, 16)]
    | 93 => [(.read, s.sp + 64, 16)]
    | 94 => [(.read, s.sp + 48, 16)]
    | 95 => [(.read, s.sp + 32, 16)]
    | 96 => [(.read, s.sp + 16, 16)]
    | 97 => [(.read, s.sp, 16)]
    | _ => []⟩

inductive Path (base delta : Address) : State → List Event → State → Prop
  | done (s) : Path base delta s [] s
  | next {k : Nat} {i : Instr} {s t : State} {tail}
      (site : k < 99) (pc : s.pc = offset base (4*k)) (live : s.status = .Running)
      (fetched : (wrapper base delta).fetchMem s.mem s.pc = some i)
      (rest : Path base delta ((wrapper base delta).evalInst i s) tail t) :
      Path base delta s (observe base k s :: tail) t

end Quic.PeerIDOk.ARM64
