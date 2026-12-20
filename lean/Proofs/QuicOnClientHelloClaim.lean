import Expected.QuicOnClientHelloMachine
import Proofs.QuicOnClientHelloWitness
import Proofs.QuicOnClientHelloDelivery
import Proofs.QuicPut24Contract

namespace Quic.OnClientHello.Registered
open TPRead.Registered (Valid)
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile Load)

set_option maxHeartbeats 3000000
set_option maxRecDepth 40000

namespace Example
open TPRead.Registered.Example (disjoint apart)

def reader (p : Profile) : ReaderPlan p :=
  ⟨TPRead.Registered.Example.calls p,TPRead.Registered.Example.target p⟩

theorem mapped (p : Profile) (good : Bool) : ReaderMap (calls p) (reader p) (layout p good) := by
  let b := layout p good
  have valid : (readerCode p b).base.toNat + (readerCode p b).size ≤ 2^64 := by
    cases p <;> decide +revert +kernel
  have pair : ∀ q ∈ [b.record,b.input,b.stack p,b.code p], apart q (readerCode p b) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    cases p <;> decide +revert +kernel
  refine ⟨fun _ => ⟨rfl,rfl,rfl⟩,TPRead.Registered.Example.destinations p,valid,
    disjoint (pair _ (by simp [b])),disjoint (pair _ (by simp [b])),
    disjoint (pair _ (by simp [b])),disjoint (pair _ (by simp [b])),?_,?_,?_⟩
  · intro k _
    change ¬ (Region.mk (linkMap p).entry (fetchImage p).length).Contains (TPRead.Registered.Example.target p k)
    unfold Region.Contains
    cases p <;> cases k <;> decide +kernel
  · intro k _
    change ¬ (Region.mk (target p .params) (TPRead.Registered.fetchImage p).length).Contains
      (TPRead.Registered.Example.target p k)
    unfold Region.Contains
    cases p <;> cases k <;> decide +kernel
  · intro k j _ _
    change TPRead.Registered.Example.target p k = TPRead.Registered.Example.target p j → k = j
    cases p <;> cases k <;> cases j <;> decide +kernel

end Example

theorem examples (p : Profile) : Examples p := by
  intro good
  obtain ⟨_,res,loc,geo,room,valid,role,wire,result⟩ := Example.witness p good
  refine ⟨Example.parent p,Example.calls p,Example.layout p good,Example.memory good,
    Example.incoming p,Example.reader p,?_,rfl,rfl,res,loc,geo,room,Example.mapped p good,valid,role,?_⟩
  · exact List.getElem?_eq_getElem _
  · have retry : sentRetry (Example.layout p good) (Example.memory good) = false := by
      change (BitVec.ofNat 64 (readLE (Example.memory good) (0x1003000#64+16).toNat 8) != 0) = false
      cases good <;> decide +kernel
    rw [incomingWire,wire,retry];exact result

variable {p : Profile} (m : Machine p)

structure Final (g : m.Guest) (t : m.CPU) : Prop where
  geometry : Geometry p (m.buffers g)
  valid : Valid (record m g)
  path : ∃ es, m.checked g es t ∧ cost steps es ≤ 376 * (input m g).length + 1412
  abi : m.abi g t
  report : ∃ n : Nat, m.status t = some (BitVec.ofNat 64 n) ∧
    Delivery p (m.buffers g) (before m g) (m.memory g t) n

theorem implements (calls : m.callees) (progress : Progress m)
    (post : Across m (Final m)) (trace : Agrees m id) : Equal (requirements m) := by
  have acc : Covered m := by
    intro l g t e h
    have f := post l g t e h
    exact ⟨f.geometry,f.valid,f.path⟩
  have abi : Across m m.abi := fun l g t e h => (post l g t e h).abi
  have ref : Results m := by
    intro l g t e h
    obtain ⟨n,status,d⟩ := (post l g t e h).report
    obtain ⟨_,eq,_⟩ := d.result.1
    have ret := congrArg Prod.fst eq
    change n = (reference _ _ _ _).1 at ret
    exact ⟨status.trans (congrArg (fun i => some (BitVec.ofNat 64 i)) ret),ret ▸ d.result⟩
  have protect : Preserved m := by
    intro l g t e h v hv
    obtain ⟨_,_,d⟩ := (post l g t e h).report
    exact d.kept v (hv.elim id (acc l g t e h).1.inputProtected)
  have rollback : Rollback m := by
    intro l g t e h bad
    obtain ⟨n,status,d⟩ := (post l g t e h).report
    exact d.rollback (by intro eq;subst n;exact bad status)
  have timing : ∀ charge : List (Observation HandlerTrace) → Nat, Agrees m charge := by
    intro charge l g t k h u e r f s vis
    obtain ⟨es,fs,left,right,code,same⟩ := trace l g t k h u e r f s vis
    exact ⟨es,fs,left,right,code,congrArg charge same⟩
  have footprint := And.intro protect acc
  have execution := And.intro progress acc
  have disclosure := And.intro ref (And.intro protect trace)
  exact ⟨ref,ref,ref,⟨protect,ref⟩,rollback,ref,footprint,⟨ref,protect⟩,
    ⟨execution,acc⟩,acc,acc,ref,acc,⟨calls,acc,examples p⟩,⟨Quic.Put24.Contract.direct_target_after_slide _,abi⟩,
    ⟨footprint,acc⟩,acc,execution,⟨execution,acc⟩,disclosure,trace,trace,timing,disclosure,timing,
    acc,⟨rollback,acc⟩,acc,acc⟩

end Quic.OnClientHello.Registered
