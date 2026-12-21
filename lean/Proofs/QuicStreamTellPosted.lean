import Proofs.QuicStreamTellActionData
import Proofs.QuicStreamTellOpenRecord
import Proofs.QuicActionGeometry

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.StreamFree.Registered (wordAt subvalid submem written wordWritten)
open Quic.Action.Registered (address ByteMemory)

def actionCommit (kind : Address) (count n : Nat) : Action.Commit :=
  ⟨count+n,24+count,⟨kind,n⟩⟩

def posted (b : Buffers) (m : Bytes) (kind : Address) (count n : Nat) : Bytes :=
  fun j => if b.actions.toNat ≤ j ∧ j < b.actions.toNat + b.capacity then
    UInt8.ofBitVec (Action.stateByte (fun i => (m (b.actions.toNat + i)).toBitVec)
      (some (actionCommit kind count n)) (j-b.actions.toNat))
    else m j

def actionRecord (b : Buffers) (count : Nat) := address b.actions (24 + count)

variable {p : Profile} {b : Buffers} {calls : Calls p} {i : Fin 5}
    {m s t : Bytes} {kind : Address} {count n : Nat} {slots : List (Nat × Address)}

theorem ActionData.commit (data : ActionData p b s kind count n) (calls : Calls p) (i : Fin 5) :
    (actionKey p b calls i count n).commit kind = some (actionCommit kind count n) := by
  change Action.append b.capacity count ⟨kind,n⟩ = _
  exact if_pos data.enough

theorem ActionData.record (data : ActionData p b s kind count n) (g : Geometry p b) :
    HeapFree.Registered.inside b.list (actionRecord b count) n ∧
    (actionRecord b count).toNat % 8 = 0 := by
  have mn : 16 ≤ n := data.admitted.2.2.1
  have step : count % 8 = 0 := data.admitted.2.1
  have aligned := g.aligned b.actions (by simp)
  have eq : (actionRecord b count).toNat = b.actions.toNat + (24+count) :=
    offset_nat g.list data.enough (by omega)
  exact ⟨inside_offset g.list data.enough (by omega),by rw [eq];omega⟩

theorem postedOutside (x : Address) (miss : ¬ b.list.Contains x) :
    posted b m kind count n x.toNat = m x.toNat := if_neg miss

theorem HandleData.post {q : Request} (src : HandleData b m q) (g : Geometry p b) :
    HandleData b (posted b m kind count n) q :=
  src.preserve g fun v hit => postedOutside _ ((List.pairwise_cons.mp g.apart).1 _ (by simp) v hit)

theorem actionWord {v : Address} {val : Nat}
    (fit : v.toNat + 8 ≤ 2^64) (small : val < 2^64)
    (read : ∀ j < 8, m (address v j).toNat = UInt8.ofBitVec (Action.byte val j)) :
    wordAt m v = BitVec.ofNat 64 val := by
  refine Eq.trans ?_ (wordWritten m v _)
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro j hj
  have pos : (address v j).toNat = v.toNat + j :=
    offset_nat (r := ⟨v,8⟩) fit (w := 1) hj (by decide)
  have eq := read j hj
  rw [pos] at eq
  unfold written HeapAlloc.Write.apply
  dsimp only
  rw [if_pos (by omega),Nat.add_sub_cancel_left,eq]
  apply UInt8.toNat_inj.mp
  simp [Action.byte,EthLib.Base.ByteOrder.toLE,Vector.getD,hj,Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt small]
  rfl

theorem postedAt (g : Geometry p b) {j : Nat} (hj : j < b.capacity) :
    posted b m kind count n (address b.actions j).toNat =
      UInt8.ofBitVec (Action.stateByte (fun i => (m (b.actions.toNat+i)).toBitVec)
        (some (actionCommit kind count n)) j) := by
  have pos : (address b.actions j).toNat = b.actions.toNat+j := offset_nat g.list (w := 1) hj (by decide)
  unfold posted
  rw [pos,if_pos (by omega),Nat.add_sub_cancel_left]

theorem ActionData.appended (data : ActionData p b s kind count n) (g : Geometry p b)
    (bank : Installed p b m s slots) {prior final : ByteMemory}
    (init : ∀ v : Address, s v.toNat = UInt8.ofBitVec (prior v))
    (last : ∀ v : Address, t v.toNat = UInt8.ofBitVec (final v))
    (done : Action.Registered.Completed (actionKey p b calls i count n) kind prior final)
    (fresh : ∀ d ∈ slots.map Prod.fst, actionOut p + 8 ≤ d ∨ d+8 ≤ actionOut p) :
    Installed p b (posted b m kind count n) t ((actionOut p,BitVec.ofNat 64 (24+count))::slots) := by
  have out := g.frameWord (outFits p) (by decide)
  have sep : b.list.Disjoint (b.scratch p) := fun v hit stk =>
    (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _ (by simp) v hit
      (submem (Geometry.scratchStack p b) stk)
  have safe (v : Address) (hl : ¬ b.list.Contains v)
      (ho : ¬ (Region.mk (cell p b (actionOut p)) 8).Contains v) : t v.toNat = s v.toNat := by
    rw [last,init,done.2.2 v hl ho]
  refine ⟨?_,?_,?_⟩
  · intro v hv
    by_cases hit : b.list.Contains v
    · let j := v.toNat-b.actions.toNat
      have bound : j < b.capacity := by simp only [Region.Contains,Buffers.list] at hit;unfold j;omega
      have pos : (address b.actions j).toNat = b.actions.toNat+j :=
        offset_nat g.list (w := 1) bound (by decide)
      have eq : address b.actions j = v := by
        apply BitVec.eq_of_toNat_eq
        rw [pos]; exact Nat.add_sub_of_le hit.1
      have before : prior (address b.actions j) = (m (b.actions.toNat+j)).toBitVec := by
        rw [← pos,eq,← bank.list g hit,init]
      have bytes := done.1 j bound
      rw [data.commit] at bytes
      simp only [actionKey] at bytes
      rw [← eq,last,postedAt g bound,bytes]
      simp only [Action.stateByte,before]
    · rw [postedOutside _ hit,safe _ hit (fun bad => hv (submem out bad)),bank.outside _ hv]
  · intro d w mem
    rcases List.mem_cons.mp mem with pair|old
    · cases pair
      have enough := data.enough
      have sz := g.size
      apply actionWord (g.frameFit (outFits p)) (by omega)
      intro j hj
      have h := done.2.1 j hj
      rw [data.commit] at h
      simp only [actionKey] at h
      rw [last,h]
      rfl
    · have inside := (bank.aligned d w old).1
      have valid := subvalid g.scratch inside
      refine (sameWord valid (v := cell p b d) ⟨Nat.le_refl _,Nat.le_refl _⟩ ?_).trans (bank.value _ _ old)
      intro v hit
      apply safe v (fun hl => sep v hl (submem inside hit))
      have hd := (bank.aligned d w old).2.1
      have apart := fresh _ (List.mem_map_of_mem old)
      simp only [Region.Contains,hd,g.cellNat (outFits p)]
      simp only [Region.Contains,hd] at hit
      dsimp only at apart
      omega
  · intro d w mem
    rcases List.mem_cons.mp mem with pair|old
    · cases pair
      exact ⟨out,g.cellNat (outFits p),g.cellAligned (outFits p) (by cases p <;> decide)⟩
    · exact bank.aligned _ _ old

end Quic.StreamTell.Registered
