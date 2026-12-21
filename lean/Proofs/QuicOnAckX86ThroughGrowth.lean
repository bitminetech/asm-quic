import Proofs.QuicOnAckX86DetectionPath
import Proofs.QuicOnAckX86GrowthBack

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {row : Receipt} {n : Address}


def GrowthShown (os : OS) (b : Buffers) (x : GrowthInput) (es : GrowthLog) :=
  ∃ c : Cpu, CCAcked.X86_64.cc c = growthPtr b ∧
    CCAcked.X86_64.sentPtr c = sentPtr os.profile b ∧
    CCAcked.X86_64.sizePtr c = sizePtr os.profile b ∧
    CCAckedRFC.X86_64.underusedPtr c = underusedPtr os.profile b ∧
    c.regs.rsp = childSP os.profile b ∧ growthValuesAt c = x ∧ es = CCAckedRFC.X86_64.expectedTrace (b.child .growth) c

theorem GrowthShown.equal {b : Buffers} {x : GrowthInput} {es fs : GrowthLog}
    (left : GrowthShown os b x es) (right : GrowthShown os b x fs) : es = fs := by
  obtain ⟨c,a1,l1,d1,n1,s1,v1,rfl⟩ := left
  obtain ⟨c',a2,l2,d2,n2,s2,v2,rfl⟩ := right
  have same := v1.trans v2.symm
  have eq : CCAckedRFC.X86_64.PublicTrace := (growthEqual os).publicControlAndAddresses
  exact eq _ _ c c' ⟨rfl,a1.trans a2.symm,l1.trans l2.symm,d1.trans d2.symm,
    s1.trans s2.symm,congrArg GrowthInput.prior same,congrArg GrowthInput.sent same,
    congrArg GrowthInput.size same,n1.trans n2.symm,congrArg GrowthInput.underused same⟩

abbrev GrowthTrace (α : Type) := DetectTrace (Sum GrowthLog α)

def growthRoute (α : Type) (a : Invocation os) (log : GrowthLog) : GrowthTrace α :=
  [Observation.step (callEvent os.profile a.b .grow),.nested .growth (.inr (.inr (.inr (.inr (.inr (.inl log))))))]

theorem throughGrowth (e : Loaded l a) (code : GrowthImage a) (y : GoneEnv a) (env : DetectEnv a) (rest : Children Cpu)
    {q : Request} {k : SpaceID} {u : Bytes} {z : Evidence}
    (act : Active a q s 814)
    (bank : Installed os.profile a.b u (bytes s.mem)
      (growthSlots os.profile row (scanSlots a q k m z n)))
    (args : GrowthRegs a s) :
    ∃ log t, Route engine os.profile a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env (growthChildren a rest))))))
      (growthRoute rest.Log a log) s t ∧
      Indexed a q k m (growthEffect a.b u row (snapshot a.b m)) z n t 819 ∧
      GrowthShown os a.b (growthInput a.b u row (snapshot a.b m)) log ∧ log.length ≤ 803 := by
  let start := invoke a.b .grow s
  obtain ⟨edge,child⟩ := enterGrowth e code act bank args
  obtain ⟨t,raw,checked,abi,mem,bound⟩ := child.execute e code
  have back := growthBack e act child abi mem
  let log := CCAckedRFC.X86_64.expectedTrace (a.b.child .growth) start
  have call : Route engine os.profile a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env (growthChildren a rest))))))
      [.nested .growth (.inr (.inr (.inr (.inr (.inr (.inl log))))))] start t :=
    .call .growth (Call.grow.present os.profile) (congrArg some child.pc) raw checked (fun _ run => growthUniqueReturn raw run)
  exact ⟨log,t,.append (.block edge (callScope e .grow)) call,back,
    ⟨start,child.args.conn,child.args.sent,child.args.size,child.args.flag,child.sp,child.values e (flagSlot a q k m z n),rfl⟩,bound⟩

end Quic.OnAck.X86_64
