import Proofs.QuicOnLossTimerTimerLayout

namespace Quic.OnLossTimer.Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.SetLossTimer.RFC9002 (inputsAt)
open Quic.SetLossTimer (spaceBase spaceLossOffset spaceFlightOffset spaceSentOffset)
open Quic.HeapAlloc.Registered (offset_nat)
set_option maxHeartbeats 800000
set_option maxRecDepth 18000

variable {p : Buffers} {pr : Profile} {mem : Bytes}

theorem match_public (read ref : Address → Address) (conn : Address)
    (now : Address) (clock : read now = ref now)
    (field : ∀ i : Nat, i ∈ publicSlots →
      read (conn + BitVec.ofNat 64 i) = ref (conn + BitVec.ofNat 64 i)) :
    inputsAt read conn now = inputsAt ref conn now := by
  have spaceWords (space : SetLossTimer.Space) :
      SetLossTimer.SpaceRecovery.mk
        (read (spaceBase conn space + spaceLossOffset))
        (read (spaceBase conn space + spaceFlightOffset))
        (read (spaceBase conn space + spaceSentOffset)) =
      SetLossTimer.SpaceRecovery.mk
        (ref (spaceBase conn space + spaceLossOffset))
        (ref (spaceBase conn space + spaceFlightOffset))
        (ref (spaceBase conn space + spaceSentOffset)) := by
    cases space <;> simp only [spaceBase,BitVec.add_assoc] <;> congr 1
    · exact field 400 (by decide)
    · exact field 832 (by decide)
    · exact field 408 (by decide)
    · exact field 896 (by decide)
    · exact field 1328 (by decide)
    · exact field 904 (by decide)
    · exact field 1392 (by decide)
    · exact field 1824 (by decide)
    · exact field 1400 (by decide)
  unfold inputsAt SetLossTimer.recovery
  congr 1
  · congr 1
    · exact funext spaceWords
    · exact field 8 (by decide)
    · exact field 16 (by decide)
    · exact field 72 (by decide)
    · exact field 2272 (by decide)
    · exact field 2280 (by decide)
    · exact field 2096 (by decide)
    · exact field 2296 (by decide)
  · exact field 2352 (by decide)
  · exact field 2360 (by decide)
  · simp only [spaceBase,BitVec.add_assoc]
    exact field 856 (by decide)


open Quic.StreamFree.Registered (wordAt written Spill subvalid submem)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.HeapFree.Registered (inside)

theorem timer_inputs (g : Geometry pr p) {m : Bytes} (prior : View p mem m)
    (read : Address → Address) (agreement : ∀ v, inside p.arena v 8 → read v = wordAt mem v) :
    inputsAt read p.connection p.clock = timers p m := by
  apply match_public
  · rw [agreement _ g.clock]
    exact (prior.arena g (i := 208) rfl (by have := g.slot;omega) (by decide)).value
  · intro i h
    obtain ⟨size,al⟩ := public_slot_bounds h
    rw [agreement _ (g.connWord size)]
    have span := g.slot
    have align := g.connAlign
    exact (prior.arena g (i := p.conn + i)
      (by unfold Buffers.connection;rw [BitVec.ofNat_add,BitVec.add_assoc])
      (by omega) (by omega)).value

def timerValue (p : Buffers) (m : Bytes) := (SetLossTimer.RFC9002.reference (timers p m)).2
def rearmed (p : Buffers) (m : Bytes) :=
  storeWord m (p.connection + 2304) (timerValue p m)

theorem Geometry.timerWord (g : Geometry pr p) : inside p.arena (p.connection + 2304) 8 :=
  g.connWord (off := 2304) (by decide)

variable {b : Buffers} {m : Bytes}
def privateStack (p : Profile) (b : Buffers) (v : Address) :=
  (b.scratch p).Contains v ∧ v.toNat < (b.fp p).toNat

def timerWrite (p : Profile) (b : Buffers) (v : Address) :=
  b.arena.Contains v ∨ privateStack p b v

theorem timer_allowed {v} (h : timerWrite pr b v) : Writable pr b v :=
  h.elim Or.inl (fun st => .inr st.1)


theorem timer_view {before n : Bytes} (g : Geometry pr b)
    (h : View b mem m)
    (kept : ∀ v : Address, ¬ privateStack pr b v → before v.toNat = mem v.toNat)
    (store : n = written before (b.connection + 2304) (timerValue b m)) :
    View b n (rearmed b m) := by
  have prior : View b before m := by
    intro v hit
    apply Eq.trans _ (h v hit)
    apply kept
    intro st
    have cell := submem (Geometry.scratchStack pr b) st.1
    exact hit.elim (fun i => (List.pairwise_cons.mp g.apart).1 _ (by simp) v i cell)
      (fun i => g.stateApart (by simp) v i cell)
  rw [store]
  exact prior.written_both _ _
theorem timer_spill {n : Bytes} {base : Address} {values : List Address} (g : Geometry pr b)
    (slots : ∀ i < values.length, Cell pr b (base + BitVec.ofNat 64 (8*i)))
    (pos : ∀ i < values.length, (b.fp pr).toNat ≤ (base + BitVec.ofNat 64 (8*i)).toNat)
    (saved : Spill base values m)
    (frame : ∀ v : Address, ¬ timerWrite pr b v → n v.toNat = m v.toNat) :
    Spill base values n := by
  intro i hi
  refine Eq.trans ?_ (saved i hi)
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro j hj
  have slot := slots i hi
  let u := base + BitVec.ofNat 64 (8*i)
  have eq : (u + BitVec.ofNat 64 j).toNat = u.toNat + j :=
    offset_nat (subvalid g.stack slot.read) (w := 1) hj (by decide)
  rw [← eq]
  apply frame
  rintro (state|st)
  · exact g.stateApart (by simp) _ state (offset_in g.stack slot.read hj)
  · have lo : (b.fp pr).toNat ≤ u.toNat := pos i hi
    exact Nat.not_lt_of_le (eq.symm ▸ Nat.le_trans lo (Nat.le_add_right _ _)) st.2

end Quic.OnLossTimer.Registered
