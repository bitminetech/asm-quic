import Expected.QuicKeyUpdateRISCV64Entry
import Expected.QuicCopyRISCV64Loop

noncomputable section
namespace Quic.KeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.KeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false


def Available (p : Placement) (base : Address) (s t : RAMMachine) :=
  Frame s t (writes p s) ∧ stackPointer t = stack s ∧ conn t = conn s ∧
    (∀ a, ¬Quic.HkdfExtract.within (bottom s) 1984 a → ¬writable (pointers base s) a →
      (view p t).byteAt a = (view p s).byteAt a)

def CopySite (s : RAMMachine) (src : Address) (i k ra : Nat) :=
  (src = conn s+1608 ∧ i = 1944 ∧ k = 48 ∧ ra = 64) ∨
  (src = conn s+1896 ∧ i = 1608 ∧ k = 48 ∧ ra = 146) ∨
  (src = tmp s ∧ (i = 1832 ∨ i = 1864) ∧ k = 32 ∧ ra = 264)

def copyInput (base : Address) (s t : RAMMachine) (src : Address) (i : Nat) : Quic.Copy.RISCV64.EntryInput :=
  ⟨copyPC base,offset (conn s) i,src,offset (stack s) 144,t⟩

structure Grants (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Prop where
  copy : ∀ t, Available p base s t → ∀ src i k ra, CopySite s src i k ra →
    t.regs.get? .PC = some (copyPC base) → t.regs.get? .x1 = some (offset base ra) →
    t.regs.get? .x10 = some (offset (conn s) i) → t.regs.get? .x11 = some src →
    t.regs.get? .x12 = some (offset (stack s) 144) →
    mappedBytes (view p t) (offset (stack s) 144) 8 = BitVec.ofNat 64 k →
    let q := copyInput base s t src i
    Quic.Copy.RISCV64.EntryReady q (view p t) ∧
    Quic.Copy.RISCV64.LoopGrants (view p t) p.physical (q.start (view p t) p.physical) q.eight (offset base ra) ∧
    Quic.Copy.RISCV64.DestinationPlacement q (view p t) p.physical
  copyUnique : ∀ src i k ra, CopySite s src i k ra → ∀ j < k, ∀ a,
    p.physical (offset (offset (conn s) i) j) = p.physical a → offset (offset (conn s) i) j = a
  expand : ∀ t, Available p base s t → ∀ d,
    Quic.ExpandLabel.RISCV64.pointers t = KeyUpdate.expand (pointers base s) d →
    Quic.ExpandLabel.RISCV64.Resources p (expandPC base) t perm
  derive : ∀ t, Available p base s t →
    Quic.DeriveKeys.RISCV64.pointers (childPC base) t = derive (pointers base s) (view p s).byteAt →
    Quic.DeriveKeys.RISCV64.Resources p (childPC base) t perm ∧
    Quic.DeriveKeys.RISCV64.Grants p (childPC base) t perm
  next : ∀ t, Available p base s t →
    Quic.NextRxKeys.RISCV64.pointers (nextPC base) t = nextArgs (pointers base s) →
    Quic.NextRxKeys.RISCV64.Environment p (nextPC base) t perm ∧
    Quic.NextRxKeys.RISCV64.Grants p (nextPC base) t perm

structure Trace where
  initial : List Event
  save : List Quic.Copy.RISCV64.Event
  promote : List Event
  move : List Quic.Copy.RISCV64.Event
  start : List Event
  client : Quic.ExpandLabel.RISCV64.Trace
  first : List Event
  copyClient : List Quic.Copy.RISCV64.Event
  repeatStep : List Event
  server : Quic.ExpandLabel.RISCV64.Trace
  second : List Event
  copyServer : List Quic.Copy.RISCV64.Event
  setup : List Event
  tx : Quic.DeriveKeys.RISCV64.Trace
  restore : List Event
  next : Quic.NextRxKeys.RISCV64.Trace
  final : List Event

def Update (p : Placement) (base : Address) (s t : RAMMachine) (perm : Native.Rights)
    (log : Quic.ExpandLabel.RISCV64.Trace) :=
  Quic.ExpandLabel.RISCV64.Entry p (expandPC base) s perm ∧
  Quic.ExpandLabel.RISCV64.RunTo p (expandPC base) s t perm log

def Call (p : Placement) (base : Address) (s t : RAMMachine) (perm : Native.Rights)
    (log : Quic.DeriveKeys.RISCV64.Trace) :=
  (Quic.DeriveKeys.RISCV64.Entry p (childPC base) s perm ∧
    Quic.DeriveKeys.RISCV64.Grants p (childPC base) s perm) ∧
  Quic.DeriveKeys.RISCV64.RunTo p (childPC base) s t perm log

def Next (p : Placement) (base : Address) (s t : RAMMachine) (perm : Native.Rights) (log : Quic.NextRxKeys.RISCV64.Trace) :=
  (Quic.NextRxKeys.RISCV64.Entry p (nextPC base) s perm ∧ Quic.NextRxKeys.RISCV64.Grants p (nextPC base) s perm) ∧
    Quic.NextRxKeys.RISCV64.RunTo p (nextPC base) s t perm log

def Run (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) (log : Trace) :=
  ∃ a b c d e f g h i j k l m n u v out,
    Path base s log.initial a ∧ log.initial.length = 26 ∧
    Quic.Copy.RISCV64.ObservedReplay a log.save b ∧ log.save.length = 51 ∧
    Path base b log.promote c ∧ log.promote.length = 13 ∧
    Quic.Copy.RISCV64.ObservedReplay c log.move d ∧ log.move.length = 51 ∧
    Path base d log.start e ∧ log.start.length = 15 ∧
    Update p base e f perm log.client ∧ Path base f log.first g ∧ log.first.length = 11 ∧
    Quic.Copy.RISCV64.ObservedReplay g log.copyClient h ∧ log.copyClient.length = 37 ∧
    Path base h log.repeatStep i ∧ log.repeatStep.length = 17 ∧
    Update p base i j perm log.server ∧ Path base j log.second k ∧ log.second.length = 11 ∧
    Quic.Copy.RISCV64.ObservedReplay k log.copyServer l ∧ log.copyServer.length = 37 ∧
    Path base l log.setup m ∧ log.setup.length ≤ 15 ∧
    Call p base m n perm log.tx ∧ Path base n log.restore u ∧ log.restore.length = 5 ∧
    Next p base u v perm log.next ∧ Path base v log.final out ∧ log.final.length = 21 ∧
    out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ i < 13, savedGpr out i = savedGpr s i) ∧
    out.regs.get? .x10 = some (conn s+1944) ∧
    Post (bottom s) 1984 (pointers base s) (view p s).byteAt (view p out).byteAt ∧
    Frame s out (writes p s)

def EqualAt (base : Address) : Prop :=
  ∀ p s t ra rb, Entry p base s ra ∧ Grants p base s ra →
    Entry p base t rb ∧ Grants p base t rb → Public p s t →
    ∃ log, Run p base s ra log ∧ Run p base t rb log

end Quic.KeyUpdate.RISCV64
