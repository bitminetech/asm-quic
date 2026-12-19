import Proofs.QuicTPReadARM64Oversize
import Proofs.QuicTPReadFraming

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

private theorem stepCons {α : Type} (charge : α → Nat) (e : Event) (es : List Event) :
    cost charge (.step e :: es.map Observation.step) = 1 + es.length := by
  simpa only [List.map_cons,List.length_cons,Nat.add_comm] using costSteps charge (e :: es)

theorem emptyCost (c : Children Arm64.State) (charge : c.Log → Nat) (b : Buffers) (p : Profile) :
    cost charge (emptyLog c p b) ≤ 52 := by
  rw [emptyLog,failureLog,costAppend,costAppend,costAppend,costSteps,costSteps,stepCons,stepCons]
  have len : 1 + (initLog p b).length + (guardLog b).length +
      (initialLog b).length + (1 + (restoreLog p b).length) = 34 := rfl
  omega

theorem firstFieldFailure (e : Loaded l a) (z : DecoderGrant a) (rest : Children Arm64.State)
    (bad : field (incomingWire a.b (bytes a.initial.mem)) = none) :
    ∃ log t, Route engine os.profile a.b (decodedChildren a rest)
        log a.initial t ∧
      First engine os.profile a.b (decodedChildren a rest) a.initial t ∧
      (∀ u, First engine os.profile a.b (decodedChildren a rest) a.initial u → t = u) ∧
      restores a t ∧ reg t 0 = 8 ∧
      (∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
        bytes t.mem v.toNat = bytes a.initial.mem v.toNat) ∧
      outcome (view (bytes a.initial.mem) a.b.connection) (view (bytes t.mem) a.b.connection)
        (incomingWire a.b (bytes a.initial.mem)) 8 ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        log ≤ 336 := by
  rcases framing_cases _ bad with empty|short|⟨id,xs,tag,missing⟩|⟨id,xs,num,body,tag,len,big⟩
  · have ends := (Remaining.initial e.geometry (bytes a.initial.mem)).end_iff.mpr empty
    obtain ⟨t,r,first,unique,abi,code,kept,out⟩ := emptyRun e ends (decodedChildren a rest)
    refine ⟨_,t,r,first,unique,abi,code,kept,out,?_⟩
    intro charge
    exact Nat.le_trans (emptyCost (decodedChildren a rest) (decoderCharge charge) a.b os.profile) (by decide)
  · obtain ⟨t,r,first,unique,abi,code,kept,out,cost⟩ := truncatedRun e z rest short
    exact ⟨_,t,r,first,unique,abi,code,kept,out,fun charge => Nat.le_trans (cost charge) (by decide)⟩
  · obtain ⟨t,r,first,unique,abi,code,kept,out,cost⟩ := shortSizeRun e z rest tag missing
    exact ⟨_,t,r,first,unique,abi,code,kept,out,fun charge => Nat.le_trans (cost charge) (by decide)⟩
  · obtain ⟨t,r,first,unique,abi,code,kept,out,cost⟩ := oversizeRun e z rest tag len big
    exact ⟨_,t,r,first,unique,abi,code,kept,out,cost⟩

theorem firstFieldTrace {d : Invocation os} {k : Load os.profile}
    (e : Loaded l a) (f : Loaded k d)
    (z : DecoderGrant a) (w : DecoderGrant d) (layoutEq : a.b = d.b)
    {ctx ctx' : Context} (pub : PublicWire ctx ctx'
      (incomingWire a.b (bytes a.initial.mem)) (incomingWire d.b (bytes d.initial.mem)))
    (bad : field (incomingWire a.b (bytes a.initial.mem)) = none) (rest : Children Arm64.State) :
    ∃ log t u, Route engine os.profile a.b (decodedChildren a rest) log a.initial t ∧
      Route engine os.profile d.b (decodedChildren d rest) log d.initial u ∧
      reg t 0 = 8 ∧ reg u 0 = 8 := by
  rcases framing_cases _ bad with empty|short|⟨id,xs,tag,missing⟩|⟨id,xs,num,body,tag,len,big⟩
  · have ends := (Remaining.initial e.geometry (bytes a.initial.mem)).end_iff.mpr empty
    obtain ⟨t,r,first,unique,abi,code,kept,out⟩ := emptyRun e ends (decodedChildren a rest)
    have ends' : d.b.start = d.b.stop := by rw [← layoutEq];exact ends
    obtain ⟨u,r',_,_,_,code',_⟩ := emptyRun f ends' (decodedChildren d rest)
    refine ⟨_,t,u,r,?_,code,code'⟩
    have same : emptyLog (decodedChildren a rest) os.profile a.b =
        emptyLog (decodedChildren d rest) os.profile d.b := by
      rw [layoutEq]
      rfl
    erw [same]
    exact r'
  · exact truncatedTrace e f z w layoutEq pub short rest
  · exact shortSizeTrace e f z w layoutEq pub tag missing rest
  · exact oversizeTrace e f z w layoutEq pub tag len big rest

end Quic.TPRead.ARM64
