import Proofs.QuicOnAckRISCV64PrepareGrowth
import Proofs.QuicOnAckRISCV64GrowthUnique
import Proofs.QuicOnAckGrowthLink
import Proofs.QuicOnAckRISCV64Launch

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {row : Receipt} {q : Request}


open Quic.Baseline (Region)
def growthText (b : Buffers) : Region := ⟨b.child .growth,136⟩

def growthBody (a : Invocation) (s : RAMMachine) :=
  CCAckedRFC.RISCV64.continued s (a.b.child .growth)
    (mappedBytes (mapping a s) (underusedPtr .linuxRV a.b) 8)

def growthCall (a : Invocation) (s : RAMMachine) : CCAcked.RISCV64.Call :=
  ⟨growthBody a s,CCAckedRFC.RISCV64.bodyBase (a.b.child .growth),growthPtr a.b,
    sentPtr .linuxRV a.b,sizePtr .linuxRV a.b,childSP .linuxRV a.b,resume a.b .grow⟩

structure GrowthImage (a : Invocation) where
  valid : (growthText a.b).Valid
  aligned : (a.b.child .growth).toNat % 4 = 0
  fixed : ∀ v, (growthText a.b).Contains v → untouched .linuxRV a.b v
  executable : ∀ v, (growthText a.b).Contains v → a.executable v
  footprint : Nat → Prop
  reserve : ∀ i, i < 8 → ¬ footprint (a.physical (growthPtr a.b) + BitVec.ofNat 64 i).toNat
  gate : ∀ s, PlatformFrame a s → ∀ t, ProtectedFrame footprint s t →
    ∀ i ∈ CCAckedRFC.RISCV64.offsets,
    InitialFetchGranules (mapping a s) t (a.b.child .growth + BitVec.ofNat 64 i)
      (CCAckedRFC.RISCV64.halfword i) (CCAckedRFC.RISCV64.halfword (i+2))
  flag : ∀ s, PlatformFrame a s → ∀ t, ProtectedFrame footprint s t →
    CCAcked.RISCV64.WordUnchanged s t (a.physical (underusedPtr .linuxRV a.b)) →
    CCAcked.RISCV64.LoadGrant (mapping a s) t (underusedPtr .linuxRV a.b) (a.physical (underusedPtr .linuxRV a.b))
  fetch : ∀ s, PlatformFrame a s → ∀ t, ProtectedFrame footprint (growthBody a s) t →
    ∀ i ∈ CCAcked.RISCV64.offsets,
    InitialFetchGranules (mapping a s) t ((growthCall a s).base + BitVec.ofNat 64 i)
      (CCAcked.RISCV64.halfword i) (CCAcked.RISCV64.highHalf (mapping a s) (growthCall a s).base i)
  load : ∀ s, PlatformFrame a s → ∀ t, ProtectedFrame footprint (growthBody a s) t →
    ∀ v, CCAcked.RISCV64.ReadAddress (growthCall a s) v →
    CCAcked.RISCV64.WordUnchanged (growthBody a s) t (a.physical v) →
    CCAcked.RISCV64.LoadGrant (mapping a s) t v (a.physical v)
  store : ∀ s, PlatformFrame a s → ∀ t, ProtectedFrame footprint (growthBody a s) t →
    OrdinaryWordWrite t (growthPtr a.b) (a.physical (growthPtr a.b))

variable {origin : RAMMachine}

structure AtGrowth (a : Invocation) (m : Bytes) (slots : List (Nat × Address)) (row : Receipt)
    (s : RAMMachine) (origin : RAMMachine := a.initial) : Prop extends Launched (origin := origin) a m (growthSlots .linuxRV row slots) .grow s where
  args : GrowthRegs a s

theorem enterGrowth (e : Loaded l a) (z : GrowthImage a) (h : Active (origin := origin) l a q s (callOffset .grow))
    (bank : Installed .linuxRV a.b m (bytes a s) (growthSlots .linuxRV row slots))
    (args : GrowthRegs a s) :
    let t := callStep l.actualEntry (callOffset .grow) (a.b.child Call.grow.kind) s
    Path engine .linuxRV a.b [callEvent a.b .grow] s t ∧ AtGrowth (origin := origin) a m slots row t := by
  intro t
  have can : (a.b.child Call.grow.kind).toNat % 4 = 0 := by
    exact z.aligned
  have start := launch .grow e h bank can
  exact ⟨start.1,start.2,⟨args.conn.callKeep (by decide),args.sent.callKeep (by decide),args.size.callKeep (by decide),args.flag.callKeep (by decide)⟩⟩

open Quic.StreamFree.Registered (readsImage)

theorem AtGrowth.linked (h : AtGrowth (origin := origin) a m slots row s) (e : Loaded l a) :
    CCAckedRFC.Registered.LinkedCall .linuxRV (a.calls (Call.grow.index .linuxRV)) (mappedRead a.physical s) (growthPtr a.b) := by
  have im : readsImage (mappedRead a.physical s) a.b.entry (fetchImage .linuxRV) := by
    intro i hi
    have hit := e.geometry.site (d := i) hi
    have fixed := h.frame.platform.ram _ (e.protectedCode _ (.inl hit))
    rw [← e.wrapper i hi]
    unfold mappedRead
    erw [fixed];rfl
  exact growthLinked e.geometry e.incoming.1 e.located e.link im

end Quic.OnAck.RISCV64
