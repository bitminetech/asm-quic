import Proofs.QuicTPReadARM64Suffix
import Proofs.QuicTPReadExtensionFailure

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

theorem malformedCost {α : Type} (charge : α → Nat) (p : Profile) (b : Buffers) (log : List (Observation α)) :
    cost charge (malformedLog p b log) ≤ cost charge log + 48 := by
  rw [malformedLog,costAppend,costAppend,stepCons,stepCons]
  have firstCost : 1 + (initLog p b).length + (1 + (restoreLog p b).length) = 31 := rfl
  omega

structure Rejected (a : Invocation os) (rest : Children Arm64.State)
    (log : List (Observation (Sum (List Quic.Vget.TraceEvent) rest.Log))) (t : Arm64.State) : Prop where
  route : Route engine os.profile a.b (decodedChildren a rest) log a.initial t
  first : First engine os.profile a.b (decodedChildren a rest) a.initial t
  unique : ∀ u, First engine os.profile a.b (decodedChildren a rest) a.initial u → t = u
  abi : restores a t
  status : reg t 0 = 8
  kept : ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
    bytes t.mem v.toNat = bytes a.initial.mem v.toNat
  result : outcome (view (bytes a.initial.mem) a.b.connection) (view (bytes t.mem) a.b.connection)
    (incomingWire a.b (bytes a.initial.mem)) 8

theorem extensionRuns {xs : Wire} {d : Invocation os} {k : Load os.profile}
    (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (rest : Children Arm64.State) (layout : a.b = d.b) {ctx ctx' : Context}
    (pub : PublicWire ctx ctx' (incomingWire a.b (bytes a.initial.mem)) (incomingWire d.b (bytes d.initial.mem)))
    (ext : Extensions (incomingWire a.b (bytes a.initial.mem)) xs) (bad : field xs = none) :
    ∃ log t u, Rejected a rest log t ∧ Rejected d rest log u ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge) log ≤
        148 * (incomingWire a.b (bytes a.initial.mem)).length + 336 := by
  let ca := decodedChildren a rest
  let cd := decodedChildren d rest
  obtain ⟨x,p₀,l₀⟩ := loopStart e ca
  obtain ⟨y,q₀,r₀⟩ := loopStart f cd
  have start : d.b.start = a.b.start := by rw [layout]
  rw [start] at r₀
  obtain ⟨log,u,v,ys,other,pub',p₁,q₁,l₁,r₁,bound⟩ :=
    skipMany e f z w rest layout ext pub l₀ r₀
  obtain ⟨suffix,u',v',p₂,q₂,l₂,r₂,limit⟩ :=
    rejectSuffix e f z w rest layout pub' bad l₁ r₁ (by intro _;simp)
  obtain ⟨t,p₃,abi,status,kept,eq⟩ := failure e ca l₂
  obtain ⟨t',q₃,abi',status',kept',eq'⟩ := failure f cd r₂
  have left : Route engine os.profile a.b ca (malformedLog os.profile a.b (log ++ suffix)) a.initial t :=
    (p₀.append (p₁.append p₂)).append p₃
  have right : Route engine os.profile d.b cd (malformedLog os.profile d.b (log ++ suffix)) d.initial t' :=
    (q₀.append (q₁.append q₂)).append q₃
  obtain ⟨first,unique⟩ := left.complete e.geometry.separate deterministic (congrArg some abi.1)
  obtain ⟨first',unique'⟩ := right.complete f.geometry.separate deterministic (congrArg some abi'.1)
  refine ⟨malformedLog os.profile a.b (log ++ suffix),t,t',
    ⟨left,first,unique,abi,status,kept,ext.rollback bad eq⟩,
    ⟨?_,first',unique',abi',status',kept',other.rollback (pub'.absent bad) eq'⟩,?_⟩
  · rw [layout];exact right
  · intro charge
    apply Nat.le_trans (malformedCost (decoderCharge charge) os.profile a.b (log ++ suffix))
    rw [costAppend]
    have := bound charge
    have := limit charge
    omega

end Quic.TPRead.ARM64
