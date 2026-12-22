import Expected.QuicOnFinMemory
import Expected.QuicFinishedMacRISCV64Outcome
import Expected.QuicOnFinRISCV64Program
import Expected.QuicHkdfExtractRISCV64Trace
import Expected.QuicTlsHashRISCV64Registered
import Models.AsmCrypto.HKDFSHA256Image

noncomputable section
namespace Quic.OnFin.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.OnFin.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


open Crypto.HMACSHA256 (Routine)

def offset (a : Address) (i : Nat) := a + BitVec.ofNat 64 i
def outer (p : Placement) (s : RAMMachine) := owns p (stackPointer s - 192) 192
def snapshot (s : RAMMachine) (i : Nat) := (savedGpr s i).getD 0

def macPC (base : Address) := base - 9600
def equalPC (base : Address) := base - 26976
def tls (s : RAMMachine) := (s.regs.get? .x18).getD 0
def secret (s : RAMMachine) := (s.regs.get? .x12).getD 0
def stop (s : RAMMachine) := (s.regs.get? .x11).getD 0
def wire (s : RAMMachine) := (s.regs.get? .x10).getD 0
def count (p : Placement) (s : RAMMachine) := (mappedBytes (view p s) (tls s+704+16) 8).toNat
def bottom (s : RAMMachine) := stackPointer s - 2112
def pointers (base : Address) (s : RAMMachine) : Args :=
  ⟨tls s,secret s,macPC base+14647,wire s,stop s⟩
def stack (s : RAMMachine) := stackPointer s - 192
def writes (p : Placement) (s : RAMMachine) (i : Nat) :=
  owns p (bottom s) 2112 i ∨ owns p (tls s+616) 32 i

def rangeAt (start : Address) (size : Nat) (a : Address) (n : Nat) :=
  (n = 1 ∨ n = 8) ∧ ∃ i, i+n ≤ size ∧ a = offset start i ∧ a.toNat % n = 0

def writeAt (_p : Placement) (s : RAMMachine) (a : Address) (n : Nat) :=
  rangeAt (stack s) 192 a n ∨ rangeAt (tls s+616) 32 a n

def readAt (p : Placement) (s : RAMMachine) (a : Address) (n : Nat) :=
  writeAt p s a n ∨ (n = 1 ∧ ∃ i < Quic.OnFin.length (pointers 0 s), a = offset (wire s) i)

structure Entry (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Prop where
  pc : s.regs.get? .PC = some base
  aligned : base.toNat % 4 = 0
  extent : base.toNat + 192 ≤ 2^64
  before : 27088 ≤ base.toNat
  loaded : ∀ i, i < 192 → (view p s).byteAt (offset base i) = (fetchImage .linuxRV)[i]!.toBitVec
  code : ∀ i, i < 192 → ¬ writes p s (p.physical (offset base i)).toNat
  initialized : Native.Initialized s
  sp : s.regs.get? .x2 = some (stackPointer s)
  stopAt : s.regs.get? .x11 = some (stop s)
  secretAt : s.regs.get? .x12 = some (secret s)
  wireAt : s.regs.get? .x10 = some (wire s)
  tlsAt : s.regs.get? .x18 = some (tls s)
  spAligned : (stackPointer s).toNat % 16 = 0
  lower : 2112 ≤ (stackPointer s).toNat
  ret : (link s).toNat % 2 = 0
  buffers : Buffers (bottom s) 2112 (pointers base s)
  literal : Quic.ExpandLabel.collect (view p s).byteAt (macPC base+14647) 8 = Quic.FinishedMac.label
  length : count p s ≤ 7440
  tlsAligned : (tls s).toNat % 8 = 0
  unique : ∀ a b, writes p s (p.physical a).toNat → p.physical a = p.physical b → a = b
  contiguous : ∀ a n, writeAt p s a n → ∀ i < n,
    p.physical (offset a i) = offset (p.physical a) i
  controls : ∀ t, Frame s t (writes p s) →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRAM : ∀ t, Frame s t (writes p s) → ∀ i n, (n = 2 ∨ n = 4) → i+n ≤ 192 →
    OrdinaryRead (view p t) t (offset base i) n (.InstructionFetch ())
  readProfile : ∀ t, Frame s t (writes p s) → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  reads : ∀ t, Frame s t (writes p s) → ∀ a n, readAt p s a n →
    OrdinaryRead (view p t) t a n (.Load .Data) ∧
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  stores : ∀ t, Frame s t (writes p s) → ∀ a n, writeAt p s a n → StoreGrant t a (p.physical a) n

inductive Path (base : Address) : RAMMachine → List Event → RAMMachine → Prop
  | done (s) : Path base s [] s
  | next {off : Nat} {s t u : RAMMachine} {tail}
      (site : off ∈ rvSites) (pc : s.regs.get? .PC = some (offset base off))
      (step : retire.run s = .ok true t) (rest : Path base t tail u) :
      Path base s (observe (offset base off) off s :: tail) u

def Public (p : Placement) (s t : RAMMachine) :=
  stackPointer s = stackPointer t ∧ secret s = secret t ∧ wire s = wire t ∧ stop s = stop t ∧ tls s = tls t ∧
  link s = link t ∧ count p s = count p t

end Quic.OnFin.RISCV64
