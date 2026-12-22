import Expected.QuicMaybeKeyUpdateMemory
import Expected.QuicKeyUpdateRISCV64Outcome
import Expected.QuicHandshakeKeysRISCV64Outcome
import Expected.QuicMessageHashMemory
import Expected.QuicExpandLabelRISCV64Outcome
import Expected.QuicTlsHashRISCV64Registered
import Expected.QuicMaybeKeyUpdateRISCV64Program

noncomputable section
namespace Quic.MaybeKeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.MaybeKeyUpdate.Registered
open Quic.KeyUpdate (Args role writable)
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

def updatePC (base : Address) := base-44720
def timerPC (base : Address) := base+160
def stack (s : RAMMachine) := stackPointer s-112
def bottom (s : RAMMachine) := stackPointer s-2096
def conn (s : RAMMachine) := (s.regs.get? .x9).getD 0
def statePtr (s : RAMMachine) := (s.regs.get? .x25).getD 0
def pointers (base : Address) (s : RAMMachine) : Args :=
  ⟨conn s,updatePC base+13839,Quic.KeyUpdate.RISCV64.childPC (updatePC base)+4150,
    offset (stack s-160) 112,offset (stack s-160-192) 112⟩
def control (p : Placement) (s : RAMMachine) := gate (conn s) (statePtr s) (view p s).byteAt
def timing (p : Placement) (s : RAMMachine) := clock (conn s) (statePtr s) (view p s).byteAt

def outer (p : Placement) (s : RAMMachine) (i : Nat) := owns p (stack s) 112 i
def extra (p : Placement) (s : RAMMachine) (i : Nat) :=
  owns p (bottom s) 1984 i ∨ ∃ a, (writable (pointers 0 s) a ∨ timerWrites (conn s) a) ∧ (p.physical a).toNat = i
def writes (p : Placement) (s : RAMMachine) (i : Nat) := outer p s i ∨ extra p s i

def writeAt (s : RAMMachine) (a : Address) (n : Nat) :=
  n = 8 ∧ ∃ i < 13, a = offset (stack s) (8 * i)

def readAt (s : RAMMachine) (a : Address) (n : Nat) := writeAt s a n ∨
  n = 8 ∧ ((∃ i ∈ [8,72,2008,2016,1352,2024], a = offset (conn s) i) ∨ a = statePtr s+200)

/-- Ordinary RAM access is quantified over all states preserving the system
    registers, resident RAM, and bytes outside the declared write set. -/
def AccessFrame (s t : RAMMachine) (area : Nat → Prop) : Prop :=
  ((∀ r, volatile r = false → t.regs.get? r = s.regs.get? r) ∧ RetainsRAM s t) ∧
  ∀ i, ¬area i → t.mem[i]? = s.mem[i]?

structure Entry (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Prop where
  pc : s.regs.get? .PC = some base
  aligned : base.toNat % 4 = 0
  extent : base.toNat + 148 ≤ 2^64
  loaded : ∀ i < 148, (view p s).byteAt (offset base i) = (fetchImage .linuxRV)[i]!.toBitVec
  code : ∀ i < 148, ¬ writes p s (p.physical (offset base i)).toNat
  initialized : Native.Initialized s
  sp : s.regs.get? .x2 = some (stackPointer s)
  updateAlign : (updatePC base).toNat % 4 = 0
  timerAlign : (timerPC base).toNat % 4 = 0
  spAligned : (stackPointer s).toNat % 16 = 0
  lower : 2096 ≤ (stackPointer s).toNat
  ret : (link s).toNat % 2 = 0
  unique : ∀ a b n, writeAt s a n → ∀ i < n,
    p.physical (offset a i) = p.physical b → offset a i = b
  contiguous : ∀ a n, writeAt s a n → ∀ i < n,
    p.physical (offset a i) = offset (p.physical a) i
  controls : ∀ t, AccessFrame s t (writes p s) →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRAM : ∀ t, AccessFrame s t (writes p s) → ∀ i n, (n = 2 ∨ n = 4) → i+n ≤ 148 →
    OrdinaryRead (view p t) t (offset base i) n (.InstructionFetch ())
  readProfile : ∀ t, AccessFrame s t (writes p s) → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  reads : ∀ t, AccessFrame s t (writes p s) → ∀ a n, readAt s a n →
    OrdinaryRead (view p t) t a n (.Load .Data) ∧
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  stores : ∀ t, AccessFrame s t (writes p s) → ∀ a n, writeAt s a n → StoreGrant t a (p.physical a) n
  layout : Bounds (bottom s) 2096 (conn s) (statePtr s)
  childSep : ∀ i < 112, ¬extra p s (p.physical (offset (stack s) i)).toNat
  stackAlias : ∀ a, ¬Quic.HkdfExtract.within (bottom s) 2096 a → ¬outer p s (p.physical a).toNat

inductive Path (base : Address) : RAMMachine → List Event → RAMMachine → Prop
  | done (s) : Path base s [] s
  | next {off : Nat} {s t u : RAMMachine} {tail}
      (site : off ∈ rvSites) (pc : s.regs.get? .PC = some (offset base off))
      (step : retire.run s = .ok true t) (rest : Path base t tail u) :
      Path base s (observe (offset base off) off s :: tail) u

def Public (p : Placement) (s t : RAMMachine) :=
  stackPointer s = stackPointer t ∧ conn s = conn t ∧ statePtr s = statePtr t ∧ link s = link t ∧
    control p s = control p t ∧ timing p s = timing p t ∧
    role (pointers 0 s) (view p s).byteAt = role (pointers 0 t) (view p t).byteAt

end Quic.MaybeKeyUpdate.RISCV64
