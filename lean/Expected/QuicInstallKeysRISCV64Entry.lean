import Expected.QuicInstallKeysMemory
import Expected.QuicMessageHashMemory
import Expected.QuicExpandLabelRISCV64Outcome
import Expected.QuicTlsHashRISCV64Registered
import Expected.QuicInstallKeysRISCV64Program

noncomputable section
namespace Quic.InstallKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InstallKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

def childPC (base : Address) := base-15312
def stack (s : RAMMachine) := stackPointer s - 112
def bottom (s : RAMMachine) := stackPointer s - 1744
def conn (s : RAMMachine) := (s.regs.get? .x9).getD 0
def idx (s : RAMMachine) := (s.regs.get? .x10).getD 0
def client (s : RAMMachine) := (s.regs.get? .x11).getD 0
def server (s : RAMMachine) := (s.regs.get? .x12).getD 0
def pointers (base : Address) (s : RAMMachine) : Args :=
  ⟨conn s,idx s,client s,server s,childPC base+4150⟩
def flagsAt (s : RAMMachine) := record (pointers 0 s)
def roleAt (s : RAMMachine) := conn s + 16

def outer (p : Placement) (s : RAMMachine) (i : Nat) := owns p (stack s) 112 i
def extra (p : Placement) (s : RAMMachine) (i : Nat) :=
  owns p (bottom s) 1632 i ∨ owns p (output (pointers 0 s)) 96 i ∨ owns p (flagsAt s) 8 i
def writes (p : Placement) (s : RAMMachine) (i : Nat) :=
  outer p s i ∨ extra p s i

def writeAt (s : RAMMachine) (a : Address) (n : Nat) :=
  (n = 8 ∧ ∃ i < 13, a = offset (stack s) (8 * i)) ∨ (n = 8 ∧ a = flagsAt s)

def readAt (s : RAMMachine) (a : Address) (n : Nat) := writeAt s a n ∨ (n = 8 ∧ a = roleAt s)

structure Entry (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Prop where
  pc : s.regs.get? .PC = some base
  aligned : base.toNat % 4 = 0
  extent : base.toNat + 120 ≤ 2^64
  loaded : ∀ i < 120, (view p s).byteAt (offset base i) = (fetchImage .linuxRV)[i]!.toBitVec
  code : ∀ i < 120, ¬ writes p s (p.physical (offset base i)).toNat
  initialized : Native.Initialized s
  sp : s.regs.get? .x2 = some (stackPointer s)
  roleAlign : (roleAt s).toNat % 8 = 0
  flagsAlign : (flagsAt s).toNat % 8 = 0
  roleValue : role (pointers base s) (view p s).byteAt = 0 ∨ role (pointers base s) (view p s).byteAt = 1
  padding : ∀ d : Direction, (Quic.HkdfExtract.atByte (flagsAt s) d.start+28).toNat % 4 = 0
  mul : ∀ t, Frame s t (writes p s) →
    (currentlyEnabled .Ext_M).run t = .ok true t ∧ (currentlyEnabled .Ext_Zmmul).run t = .ok true t
  spAligned : (stackPointer s).toNat % 16 = 0
  lower : 1744 ≤ (stackPointer s).toNat
  ret : (link s).toNat % 2 = 0
  unique : ∀ a b n, writeAt s a n → ∀ i < n,
    p.physical (offset a i) = p.physical b → offset a i = b
  contiguous : ∀ a n, writeAt s a n → ∀ i < n,
    p.physical (offset a i) = offset (p.physical a) i
  controls : ∀ t, Frame s t (writes p s) →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRAM : ∀ t, Frame s t (writes p s) → ∀ i n, (n = 2 ∨ n = 4) → i+n ≤ 120 →
    OrdinaryRead (view p t) t (offset base i) n (.InstructionFetch ())
  readProfile : ∀ t, Frame s t (writes p s) → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  reads : ∀ t, Frame s t (writes p s) → ∀ a n, readAt s a n →
    OrdinaryRead (view p t) t a n (.Load .Data) ∧
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  stores : ∀ t, Frame s t (writes p s) → ∀ a n, writeAt s a n → StoreGrant t a (p.physical a) n
  inputs : Buffers (bottom s) 1744 (pointers base s)
  labels : Quic.ExpandLabel.collect (view p s).byteAt (childPC base+4150) 22 = Quic.DeriveKeys.labels
  childAlign : (childPC base).toNat % 4 = 0
  expandSep : ∀ i < 112, ¬extra p s (p.physical (offset (stack s) i)).toNat
  stackAlias : ∀ a, ¬Quic.HkdfExtract.within (bottom s) 1744 a → ¬outer p s (p.physical a).toNat

inductive Path (base : Address) : RAMMachine → List Event → RAMMachine → Prop
  | done (s) : Path base s [] s
  | next {off : Nat} {s t u : RAMMachine} {tail}
      (site : off ∈ rvSites) (pc : s.regs.get? .PC = some (offset base off))
      (step : retire.run s = .ok true t) (rest : Path base t tail u) :
      Path base s (observe (offset base off) off s :: tail) u

def Public (p : Placement) (s t : RAMMachine) :=
  stackPointer s = stackPointer t ∧ conn s = conn t ∧ idx s = idx t ∧ client s = client t ∧
    server s = server t ∧ link s = link t ∧
    role (pointers 0 s) (view p s).byteAt = role (pointers 0 t) (view p t).byteAt

end Quic.InstallKeys.RISCV64
