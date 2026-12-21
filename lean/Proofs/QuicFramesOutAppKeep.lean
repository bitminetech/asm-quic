import Proofs.QuicFramesOutAppReturn
import Proofs.QuicFramesOutAppExact

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot address)
open Quic.AppFrames.Registered (Slot SlotWords Updated)

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {q : State}
    {slots : List (Nat × Address)} {n : Nat}

variable {r : Address} {targets : ApplicationTargets}


set_option maxHeartbeats 3200000

def NoJobs (xs : List Slot) :=
  ∀ src f ls, Slot.assigned src f ls ∈ xs → False

theorem noJobs (xs : List Slot) (req : AppFrames.Request) (s : AppFrames.State)
    (v : StreamOut.QueueView)
    (none : ∀ i, ((xs.map (AppFrames.Registered.entry v)).foldl
      (AppFrames.visit req) s).changed i = Option.none) :
    NoJobs xs ∧ ∀ i, s.changed i = Option.none := by
  induction xs generalizing s with
  | nil => exact ⟨(by intro src f ls h;cases h),none⟩
  | cons x xs ih =>
    have ⟨tail,first⟩ := ih (AppFrames.visit req s (AppFrames.Registered.entry v x)) none
    cases x with
    | unassigned i =>
      refine ⟨?_,first⟩
      intro src f ls h
      rcases List.mem_cons.mp h with bad|hit
      · cases bad
      · exact tail _ _ _ hit
    | assigned src f ls =>
      have bad := first src.slot
      simp only [AppFrames.Registered.entry,AppFrames.visit,if_true,reduceCtorEq] at bad

def AppKeep (p : Profile) (b : Buffers) (q : State) (r : Address) (targets : ApplicationTargets)
    (t u : Bytes) := AppFrames.Registered.DataKeep p (appBuf p b q r targets) t u

theorem Geometry.afterApp (g : Geometry p b) (room : b.start+q.app.wire.length ≤ 1184)
    (keep : AppKeep p b q r targets t u)
    {v : Address} (live : b.state.Contains v)
    (away : ∀ z ∈ (appBuf p b q r targets).changed, ¬ z.Contains v) :
    u v.toNat = t v.toNat := by
  have outside := (List.pairwise_cons.mp g.apart).1
  have stack (hit : (b.scratch p).Contains v) : False :=
    outside (b.stack p) (by simp) v live (submem (Geometry.scratchStack p b) hit)
  exact keep v ⟨away,outside b.record (by simp) v live,
    fun h => g.stateWire v live (submem (g.appWire (r := r) (targets := targets) room) h),
    fun h => stack (submem g.appOut h),
    fun h => stack (submem (g.appScratch (q := q) (r := r) (targets := targets)) h)⟩

theorem DataView.appSpaceWord (h : DataView p b orig m q) (g : Geometry p b)
    (bank : Installed p b m t slots) (keep : AppKeep p b q r targets t u)
    {i : Nat} (fit : i+8 ≤ 496) :
    wordAt u (b.sprec + BitVec.ofNat 64 i) = wordAt m (b.sprec + BitVec.ofNat 64 i) := by
  have hit := g.spaceRead fit
  refine Eq.trans ?_ (bank.arenaWord g hit)
  have valid := subvalid g.state hit
  apply sameWord valid (includes (Nat.le_refl 8))
  intro v live
  apply g.afterApp h.room keep (submem hit live)
  have pos : (b.sprec+BitVec.ofNat 64 i).toNat =
      b.connection.toNat + (344+496*b.space+i) := by
    rw [Buffers.sprec,BitVec.add_assoc,← BitVec.ofNat_add]
    exact offset_nat (subvalid g.state g.connRange) (w := 8)
      (by change _ ≤ 2520;have := g.space;omega) (by decide)
  have span (z : Field) (off : z = .flags ∨ z = .retire ∨ z = .charged) :
      ¬ (Region.mk (z.loc b) 8).Contains v := by
    have := g.space
    simp only [Region.Contains,Field.nat g,pos] at live ⊢
    rcases off with rfl|rfl|rfl <;> simp only [Field.index] <;> omega
  intro z hz
  simp only [AppFrames.Registered.Buffers.changed,List.mem_append,List.mem_cons,List.not_mem_nil,
    or_false,List.mem_flatMap] at hz
  rcases hz with (rfl|rfl|rfl)|⟨x,hx,field⟩
  · exact span .flags (.inl rfl)
  · exact span .retire (.inr (.inl rfl))
  · exact span .charged (.inr (.inr rfl))
  · have endSlot := g.streamEnd (x := x) hx
    have base := g.streamNat (x := x) hx
    have valid := g.state
    have := g.conn
    have := g.space
    simp only [Region.Valid,Buffers.state] at valid
    simp only [Region.Contains,pos,g.connection_nat] at live
    cases x with
    | unassigned => contradiction
    | assigned src f ls =>
      change z ∈ b.fields src.slot at field
      simp only [Slot.index,Buffers.fields,List.mem_cons,List.not_mem_nil,or_false,
        Buffers.streamOffset] at field base endSlot
      rcases field with rfl|rfl|rfl|rfl <;>
        simp [Region.Contains,BitVec.toNat_add] <;>
        rw [Nat.mod_eq_of_lt (by omega)] <;> omega

theorem DataView.appUnvisited (h : DataView p b orig m q) (g : Geometry p b)
    (bank : Installed p b m t slots) (keep : AppKeep p b q r targets t u)
    (unseen : ∀ i, q.app.changed i = none)
    (empty : ∀ i, (appResult b orig q).changed i = none) :
    ∀ x ∈ b.slots, SlotWords (b.stream x.index) (wordAt orig) (wordAt u) := by
  have vacant := (noJobs b.slots (appInput (readRequest b orig) q)
    (AppFrames.controls (appInput (readRequest b orig) q)
      (AppFrames.initial q.app.flags q.app.pending q.app.connSent q.app.gate q.app.packet))
    (view b (wordAt orig) (byteView orig)) empty).1
  intro x hx d fit
  have hit := g.streamRead hx fit
  refine Eq.trans ?_ ((bank.arenaWord g hit).trans (h.unvisited unseen x hx d fit))
  apply sameWord (subvalid g.state hit) (includes (Nat.le_refl 8))
  intro v live
  apply g.afterApp h.room keep (submem hit live)
  have miss (z : Field) : ¬ (Region.mk (z.loc b) 8).Contains v := by
    have pos : (b.stream x.index+BitVec.ofNat 64 d).toNat = (b.stream x.index).toNat+d :=
      offset_nat (g.slot hx) fit (by decide)
    have := z.bounds g
    have := g.conn
    simp only [Region.Contains,Field.nat g,g.connection_nat,pos,g.streamNat hx,
      Buffers.streamOffset] at live ⊢
    omega
  intro z hz
  simp only [AppFrames.Registered.Buffers.changed,List.mem_append,List.mem_cons,List.not_mem_nil,
    or_false,List.mem_flatMap] at hz
  rcases hz with (rfl|rfl|rfl)|⟨y,hy,field⟩
  · exact miss .flags
  · exact miss .retire
  · exact miss .charged
  · cases y with
    | unassigned => contradiction
    | assigned src f ls => exact False.elim (vacant src f ls hy)

end Quic.FramesOut.Registered
