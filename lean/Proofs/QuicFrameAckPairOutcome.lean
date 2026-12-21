import Proofs.QuicFrameAckPairSetup
import Proofs.QuicFrameAckChange

namespace Quic.FrameAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt subinside submem)
open Quic.Put24.Contract (Profile)
open PairCall (stack output)

variable {p : Profile} {b : Buffers} {m t u : Bytes} {xs ys : Slots} {wire : Wire}
  {status : Option Address}

def PairFrame (p : Profile) (b : Buffers) (t u : Bytes) :=
  ∀ v, ¬ (stack p b).Contains v → ¬ (output p b).Contains v → u v.toNat = t v.toNat

def PairAway (p : Profile) (xs : Slots) :=
  ∀ j ∈ xs.map Prod.fst, sharedOffset p+48 ≤ j ∨ j+8 ≤ sharedOffset p+24

theorem PairFrame.scratch (f : PairFrame p b t u) (g : Geometry p b) :
    UnchangedExcept (b.scratch p) t u :=
  fun v h => f v (fun x => h (submem (PairCall.stackHit g) x))
    (fun x => h (submem (PairCall.outputHit g) x))

theorem Working.afterPair (h : Working p b m t xs ys) (g : Geometry p b)
    (away : PairAway p xs) (f : PairFrame p b t u) : Working p b m u xs ys := by
  classical
  have sc := f.scratch g
  have stackIn := Geometry.scratchStack p b
  have arena : b.state.Disjoint (b.stack p) := (List.pairwise_cons.mp g.apart).1 _ (by simp)
  have work : (b.stack p).Disjoint b.workspace :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _ (by simp)
  refine ⟨fun v hv => (sc v (hv _ (by simp))).trans (h.fixed v hv),
    fun v hv => (sc v fun hit => arena v hv (submem stackIn hit)).trans (h.arena v hv),?_,
    h.work.keep g.workspace (fun v hv => sc v fun hit => work v (submem stackIn hit) hv)⟩
  let mid : Bytes := fun i => if (stack p b).Contains (BitVec.ofNat 64 i) then u i else t i
  have kept : Words (b.locals p) mid xs := by
    refine h.bank.keep g.frameValid (fun v hit => ?_)
    have no : ¬ (stack p b).Contains v := fun x => PairCall.stackBefore g v x hit
    simp [mid,no]
  refine kept.except g.frameValid (d := sharedOffset p+24) (n := 24)
    (Geometry.sharedFit p (by decide)) (by decide) ?_ away
  intro v hit
  simp only [mid,BitVec.ofNat_toNat]
  split
  · rfl
  · rename_i no
    exact f v no (by rw [PairCall.output,arg_eq];exact hit)

def PairStores (p : Profile) (b : Buffers) (u : Bytes) (v : V2.Output) :=
  wordAt u (arg p b 24) = BitVec.ofNat 64 v.2.1 ∧
  wordAt u (arg p b 32) = BitVec.ofNat 64 v.2.2 ∧
  wordAt u (arg p b 40) = BitVec.ofNat 64 v.1

def PairReply (p : Profile) (b : Buffers) (u : Bytes) (wire : Wire) (status : Option Address) :=
  match V2.result wire with
  | .error code => code = 2 ∧ status = some 2
  | .ok v => status = some 0 ∧ PairStores p b u v

def PairResult (p : Profile) (b : Buffers) (m u : Bytes) (xs ys : Slots)
    (wire : Wire) (status : Option Address) : Prop :=
  match V2.reference wire with
  | .error code => code = 2 ∧ status = some 2 ∧ Working p b m u xs ys
  | .ok (n,gap,len,_) => status = some 0 ∧ Working p b m u
      ((sharedOffset p + 40,BitVec.ofNat 64 n)::
       (sharedOffset p + 32,BitVec.ofNat 64 len)::
       (sharedOffset p + 24,BitVec.ofNat 64 gap)::xs) ys

theorem pairOutcome (g : Geometry p b) (h : Working p b m t xs ys)
    (away : PairAway p xs) (f : PairFrame p b t u) (reply : PairReply p b u wire status) :
    PairResult p b m u xs ys wire status := by
  have kept := h.afterPair g away f
  unfold PairResult
  unfold PairReply V2.result at reply
  cases ref : V2.reference wire with
  | error code =>
    rw [ref] at reply
    exact ⟨reply.1,reply.2,kept⟩
  | ok v =>
    obtain ⟨n,gap,len,rest⟩ := v
    rw [ref] at reply
    obtain ⟨zero,x,y,z⟩ := reply
    rw [arg_eq] at x y z
    have i := kept.bank.cons (i := sharedOffset p+24) (w := BitVec.ofNat 64 gap)
      (Geometry.sharedFit p (by decide)) x
    have j := i.cons (i := sharedOffset p+32) (w := BitVec.ofNat 64 len)
      (Geometry.sharedFit p (by decide)) y
    exact ⟨zero,kept.fixed,kept.arena,j.cons (i := sharedOffset p+40)
      (Geometry.sharedFit p (by decide)) z,kept.work⟩

end Quic.FrameAck.Registered
