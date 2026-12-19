import Proofs.QuicTPReadRISCV64Oversize
import Proofs.QuicTPReadFraming

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

private theorem stepCons {α : Type} (charge : α → Nat) (e : Event) (es : List Event) :
    cost charge (.step e :: es.map Observation.step) = 1 + es.length := by
  simpa only [List.map_cons,List.length_cons,Nat.add_comm] using costSteps charge (e :: es)

theorem emptyCost (c : Children RAMMachine) (charge : c.Log → Nat) (b : Buffers) :
    cost charge (emptyLog c b) ≤ 52 := by
  rw [emptyLog,failureLog,costAppend,costAppend,costAppend,costSteps,costSteps,stepCons,stepCons]
  have len : 1 + (initLog b).length + (guardLog b).length +
      (initialLog b).length + (1 + (restoreLog b).length) = 52 := rfl
  omega

theorem firstFieldFailure (e : Loaded l a) (z : DecoderGrant a) (rest : Children RAMMachine)
    (bad : field (incomingWire a.b (bytes a a.initial)) = none) :
    ∃ log t, Route engine .linuxRV a.b (decodedChildren a rest)
        log a.initial t ∧
      First engine .linuxRV a.b (decodedChildren a rest) a.initial t ∧
      (∀ u, First engine .linuxRV a.b (decodedChildren a rest) a.initial u → t = u) ∧
      restores a t ∧ HasWord t 10 8 ∧
      (∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
        bytes a t v.toNat = bytes a a.initial v.toNat) ∧
      outcome (view (bytes a a.initial) a.b.connection) (view (bytes a t) a.b.connection)
        (incomingWire a.b (bytes a a.initial)) 8 ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        log ≤ 336 := by
  rcases framing_cases _ bad with empty|short|⟨id,xs,tag,missing⟩|⟨id,xs,num,body,tag,len,big⟩
  · have ends := (Remaining.initial e.geometry (bytes a a.initial)).end_iff.mpr empty
    obtain ⟨t,r,first,unique,abi,code,kept,out⟩ := emptyRun e ends (decodedChildren a rest)
    refine ⟨_,t,r,first,unique,abi,code,kept,out,?_⟩
    intro charge
    exact Nat.le_trans (emptyCost (decodedChildren a rest) (decoderCharge charge) a.b) (by decide)
  · obtain ⟨t,r,first,unique,abi,code,kept,out,cost⟩ := truncatedRun e z rest short
    exact ⟨_,t,r,first,unique,abi,code,kept,out,fun charge => Nat.le_trans (cost charge) (by decide)⟩
  · obtain ⟨t,r,first,unique,abi,code,kept,out,cost⟩ := shortSizeRun e z rest tag missing
    exact ⟨_,t,r,first,unique,abi,code,kept,out,fun charge => Nat.le_trans (cost charge) (by decide)⟩
  · obtain ⟨t,r,first,unique,abi,code,kept,out,cost⟩ := oversizeRun e z rest tag len big
    exact ⟨_,t,r,first,unique,abi,code,kept,out,cost⟩

theorem firstFieldTrace {d : Invocation} {k : Load .linuxRV}
    (e : Loaded l a) (f : Loaded k d)
    (z : DecoderGrant a) (w : DecoderGrant d) (layoutEq : a.b = d.b)
    {ctx ctx' : Context} (pub : PublicWire ctx ctx'
      (incomingWire a.b (bytes a a.initial)) (incomingWire d.b (bytes d d.initial)))
    (bad : field (incomingWire a.b (bytes a a.initial)) = none) (rest : Children RAMMachine) :
    ∃ log t u, Route engine .linuxRV a.b (decodedChildren a rest) log a.initial t ∧
      Route engine .linuxRV d.b (decodedChildren d rest) log d.initial u ∧
      HasWord t 10 8 ∧ HasWord u 10 8 := by
  rcases framing_cases _ bad with empty|short|⟨id,xs,tag,missing⟩|⟨id,xs,num,body,tag,len,big⟩
  · have ends := (Remaining.initial e.geometry (bytes a a.initial)).end_iff.mpr empty
    obtain ⟨t,r,first,unique,abi,code,kept,out⟩ := emptyRun e ends (decodedChildren a rest)
    have ends' : d.b.start = d.b.stop := by rw [← layoutEq];exact ends
    obtain ⟨u,r',_,_,_,code',_⟩ := emptyRun f ends' (decodedChildren d rest)
    refine ⟨_,t,u,r,?_,code,code'⟩
    have same : emptyLog (decodedChildren a rest) a.b =
        emptyLog (decodedChildren d rest) d.b := by
      rw [layoutEq]
      rfl
    erw [same]
    exact r'
  · exact truncatedTrace e f z w layoutEq pub short rest
  · exact shortSizeTrace e f z w layoutEq pub tag missing rest
  · exact oversizeTrace e f z w layoutEq pub tag len big rest

end Quic.TPRead.RISCV64
