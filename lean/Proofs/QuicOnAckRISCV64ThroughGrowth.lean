import Proofs.QuicOnAckRISCV64DetectionPath
import Proofs.QuicOnAckRISCV64GrowthBack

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

variable {slots : List (Nat × Address)} {row : Receipt} {n : Address}


def GrowthShown (b : Buffers) (x : GrowthInput) (es : GrowthLog) :=
  ∃ c : CCAckedRFC.RISCV64.Context, c.base = b.child .growth ∧ c.body.p.cc = growthPtr b ∧
    c.body.p.sentPtr = sentPtr .linuxRV b ∧
    c.body.p.sizePtr = sizePtr .linuxRV b ∧
    c.flagPtr = underusedPtr .linuxRV b ∧
    growthValuesAt c = x ∧ es = CCAckedRFC.RISCV64.expectedTrace c

theorem GrowthShown.equal {b : Buffers} {x : GrowthInput} {es fs : GrowthLog}
    (left : GrowthShown b x es) (right : GrowthShown b x fs) : es = fs := by
  obtain ⟨c,b1,a1,l1,d1,n1,v1,rfl⟩ := left
  obtain ⟨c',b2,a2,l2,d2,n2,v2,rfl⟩ := right
  have same := v1.trans v2.symm
  have eq : CCAckedRFC.RISCV64.PublicTrace := CCAckedRFC.RISCV64.linux_equal.publicControlAndAddresses
  have base := b1.trans b2.symm
  have body := c.bodyBaseEq.trans ((congrArg CCAckedRFC.RISCV64.bodyBase base).trans c'.bodyBaseEq.symm)
  exact eq c c' ⟨base,body,a1.trans a2.symm,l1.trans l2.symm,d1.trans d2.symm,
    congrArg GrowthInput.prior same,congrArg GrowthInput.sent same,
    congrArg GrowthInput.size same,n1.trans n2.symm,congrArg GrowthInput.underused same⟩

abbrev GrowthTrace (α : Type) := DetectTrace (Sum GrowthLog α)

def growthRoute (α : Type) (a : Invocation) (log : GrowthLog) : GrowthTrace α :=
  [Observation.step (callEvent a.b .grow),.nested .growth (.inr (.inr (.inr (.inr (.inr (.inl log))))))]

theorem throughGrowth {origin : RAMMachine} (e : Loaded l a) (code : GrowthImage a) (y : GoneEnv a) (env : DetectEnv a) (rest : Children RAMMachine)
    {q : Request} {k : SpaceID} {u : Bytes} {z : Evidence}
    (act : Active (origin := origin) l a q s 632)
    (bank : Installed .linuxRV a.b u (bytes a s)
      (growthSlots .linuxRV row (scanSlots a q k m z n)))
    (args : GrowthRegs a s) (index : HasWord s 22 n) (batch : HasWord s 23 z.flags) (selected : HasWord s 24 (k.ptr a.b)) :
    ∃ log t, Route engine .linuxRV a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env (growthChildren a rest))))))
      (growthRoute rest.Log a log) s t ∧
      Indexed (origin := t) l a q k m (growthEffect a.b u row (snapshot a.b m)) z n t 636 ∧
      GrowthShown a.b (growthInput a.b u row (snapshot a.b m)) log ∧ log.length ≤ 803 := by
  let start := callStep l.actualEntry (callOffset .grow) (a.b.child .growth) s
  obtain ⟨edge,child⟩ := enterGrowth e code act bank args
  obtain ⟨t,raw,checked,abi,mem,bound⟩ := child.execute e code
  have back := growthBack e code act child index batch selected abi mem
  let log := CCAckedRFC.RISCV64.expectedTrace (child.context e code)
  have call : Route engine .linuxRV a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env (growthChildren a rest))))))
      [.nested .growth (.inr (.inr (.inr (.inr (.inr (.inl log))))))] start t :=
    .call .growth (Call.grow.present .linuxRV) child.pc raw checked (fun _ run => growthUniqueReturn raw run)
  exact ⟨log,t,.append (.block edge (callScope e .grow)) call,back,
    ⟨child.context e code,rfl,rfl,rfl,rfl,rfl,child.values e code (flagSlot a q k m z n),rfl⟩,bound⟩

end Quic.OnAck.RISCV64
