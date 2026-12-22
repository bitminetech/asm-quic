import Expected.QuicSendVNKey
import Expected.QuicSendVNRISCV64Program
import Expected.QuicRandomRISCV64Outcome
import Expected.QuicActionRISCV64

noncomputable section
namespace Quic.SendVN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.SendVN.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


def randomPC (base : Address) := base - 45568
def actionPC (base : Address) := base - 45200
def shaPC (base : Address) := Quic.Random.RISCV64.shaPC (randomPC base)
def pointers (s : RAMMachine) : Pointers :=
  ⟨(s.regs.get? .x10).getD 0,(s.regs.get? .x21).getD 0,(s.regs.get? .x25).getD 0,(s.regs.get? .x26).getD 0⟩
def rd (p : Placement) (s : RAMMachine) : Words := fun a => mappedBytes (view p s) a 8
def data (p : Placement) (s : RAMMachine) := layout (rd p s) (pointers s)
def stack (s : RAMMachine) := stackPointer s - 160
def stackFree (s : RAMMachine) (a : Address) :=
  a.toNat < (stackPointer s).toNat - 864 ∨ (stackPointer s).toNat ≤ a.toNat
def free (p : Placement) (s : RAMMachine) := Clear (pointers s) (data p s) (stackFree s)
def outer (p : Placement) (s : RAMMachine) := owns p (stack s) 160
def writes (p : Placement) (s : RAMMachine) (i : Nat) :=
  outer p s i ∨ owns p (stack s-704) 704 i ∨ owns p ((pointers s).node+256) 8 i ∨
    owns p (data p s).actions (data p s).extent i

def within (base : Address) (n : Nat) (a : Address) (k : Nat) :=
  (k = 1 ∨ k = 8) ∧ ∃ i, i+k ≤ n ∧ a = offset base i ∧ a.toNat % k = 0

def writeAt (p : Placement) (s : RAMMachine) (a : Address) (n : Nat) :=
  (n = 8 ∧ ∃ i < 20, a = offset (stack s) (8 * i)) ∨
  (n = 8 ∧ ∃ i < 28, a = offset (stack s-224) (8 * i)) ∨
  (n = 8 ∧ a = (pointers s).node+256) ∨ within (data p s).actions (data p s).extent a n

def readAt (p : Placement) (s : RAMMachine) (a : Address) (n : Nat) :=
  (n = 8 ∧ ∃ i < 20, a = offset (stack s) (8 * i)) ∨
  (n = 8 ∧ ∃ i < 28, a = offset (stack s-224) (8 * i)) ∨
  (n = 1 ∧ ∃ i < 32, a = offset (stack s-224+176) i) ∨
  within ((pointers s).node+224) 40 a n ∨ within (pointers s).header 32 a n ∨
  within (pointers s).event 56 a n ∨ within (pointers s).scratch 16 a n ∨
  within (data p s).actions (data p s).extent a n ∨
  within (data p s).dcid (data p s).d a n ∨ within (data p s).scid (data p s).s a n

def keyAt (p : Placement) (base : Address) (s : RAMMachine) :=
  actionKey (data p s) (actionPC base) (stack s+128) (stack s+144) (stack s) (base+68)

def protectedByte (p : Placement) (base : Address) (s : RAMMachine) (i : Nat) :=
  ∀ a, (a,8) ∈ Quic.Action.Registered.expectedWrites (keyAt p base s) → ¬ owns p a 8 i

structure ActionRAM (p : Placement) (base : Address) (s : RAMMachine) : Prop where
  executable : p.executable (base+68)
  misa : s.regs.get? .misa = some 0x800000000014112d
  senvcfg : s.regs.get? .senvcfg = some 0
  menvcfg : s.regs.get? .menvcfg = some 0
  fetch : ∀ t, Frame s t (writes p s) → ∀ u, ResidentFrame (protectedByte p base s) t u →
    ∀ j ∈ Quic.Action.RISCV64.offsets,
    InitialFetchGranules (view p u) u (offset (actionPC base) j)
      (Quic.Action.RISCV64.halfword j) (Quic.Action.RISCV64.halfword (j+2))
  read : ∀ t, Frame s t (writes p s) → ∀ u, ResidentFrame (protectedByte p base s) t u →
    ∀ a w, (a,w) ∈ Quic.Action.Registered.expectedReads .linuxRV (keyAt p base s) →
    OrdinaryRead (view p u) u a w (.Load .Data) ∧
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run u = .ok (.Virtaddr a) u
  store : ∀ t, Frame s t (writes p s) → ∀ u, ResidentFrame (protectedByte p base s) t u → ∀ a,
    (a,8) ∈ Quic.Action.Registered.expectedWrites (keyAt p base s) →
      OrdinaryWordWrite u a (p.physical a)
  text : ∀ i < Quic.Action.RISCV64.image.length,
    ¬ writes p s (p.physical (offset (actionPC base) i)).toNat

structure Entry (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Prop where
  pc : s.regs.get? .PC = some base
  aligned : base.toNat % 4 = 0
  extent : base.toNat + 436 ≤ 2^64
  before : 46176 ≤ base.toNat
  loaded : ∀ i, validBytes i 1 → (view p s).byteAt (offset base i) = codeByte i
  code : ∀ i, validBytes i 1 → ¬ writes p s (p.physical (offset base i)).toNat
  initialized : Native.Initialized s
  sp : s.regs.get? .x2 = some (stackPointer s)
  arg : s.regs.get? .x10 = some (pointers s).header
  event : s.regs.get? .x21 = some (pointers s).event
  node : s.regs.get? .x25 = some (pointers s).node
  scratch : s.regs.get? .x26 = some (pointers s).scratch
  spAligned : (stackPointer s).toNat % 16 = 0
  lower : 864 ≤ (stackPointer s).toNat
  ret : (link s).toNat % 2 = 0
  geometry : Geometry (rd p s) (pointers s) (data p s) (stackFree s) (fun _ => True)
  linkSite : ActionLink .linuxRV (actionPC base) (base+64)
  action : ActionRAM p base s
  unique : ∀ a b, writes p s (p.physical a).toNat → p.physical a = p.physical b → a = b
  contiguous : ∀ a n, writeAt p s a n → ∀ i < n,
    p.physical (offset a i) = offset (p.physical a) i
  controls : ∀ t, Frame s t (writes p s) →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRAM : ∀ t, Frame s t (writes p s) → ∀ i n, (n = 2 ∨ n = 4) → validBytes i n →
    OrdinaryRead (view p t) t (offset base i) n (.InstructionFetch ())
  readProfile : ∀ t, Frame s t (writes p s) → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  reads : ∀ t, Frame s t (writes p s) → ∀ a n, readAt p s a n →
    OrdinaryRead (view p t) t a n (.Load .Data) ∧
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  stores : ∀ t, Frame s t (writes p s) → ∀ a n, writeAt p s a n → StoreGrant t a (p.physical a) n
  randomImage : ∀ i, Quic.Random.RISCV64.validBytes i 1 →
    (view p s).byteAt (offset (randomPC base) i) = Quic.Random.RISCV64.codeByte i
  randomCode : ∀ i, Quic.Random.RISCV64.validBytes i 1 →
    ¬ writes p s (p.physical (offset (randomPC base) i)).toNat
  randomFetch : ∀ t, Frame s t (writes p s) → ∀ i n, (n = 2 ∨ n = 4) →
    Quic.Random.RISCV64.validBytes i n →
    OrdinaryRead (view p t) t (offset (randomPC base) i) n (.InstructionFetch ())
  shaAlign : (shaPC base).toNat % 8 = 0
  shaEnd : (shaPC base).toNat + Crypto.RISCV64.image.size ≤ 2^64
  shaLoaded : ∀ i < Crypto.RISCV64.image.size,
    (view p s).byteAt (offset (shaPC base) i) = Crypto.RISCV64.image[i]!.toBitVec
  shaSep : ∀ i < Crypto.RISCV64.image.size, ¬writes p s (p.physical (offset (shaPC base) i)).toNat
  lease : ∀ t, stackPointer t = stack s → Frame s t (writes p s) → ∀ u, Frame s u (writes p s) →
    Quic.Random.RISCV64.Lease p (randomPC base) t u perm

inductive Path (base : Address) : RAMMachine → List Event → RAMMachine → Prop
  | done (s) : Path base s [] s
  | next {off : Nat} {s t u : RAMMachine} {tail}
      (site : off ∈ sites) (pc : s.regs.get? .PC = some (offset base off))
      (step : retire.run s = .ok true t) (rest : Path base t tail u) :
      Path base s (observe (offset base off) off s :: tail) u

def Public (p : Placement) (s t : RAMMachine) :=
  stackPointer s = stackPointer t ∧ pointers s = pointers t ∧ data p s = data p t ∧ link s = link t

end Quic.SendVN.RISCV64
