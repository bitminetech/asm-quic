import Proofs.QuicStreamTellOpenBytes

namespace Quic.StreamTell.Registered
set_option maxHeartbeats 3000000
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (written wordAt subvalid submem)
open Quic.HeapFree.Registered (inside)

/-- The committed suffix starts immediately after the caller's existing actions. -/
structure PublishedList (b : Buffers) (initial m : Bytes) (start : Nat) (q : Request) (s : State) : Prop where
  source : RoomSource b m q s
  count : s.count = start + (encoded q s).length
  aligned : s.count % 8 = 0
  records : byteRun m (b.actions.toNat + (24+start)) (encoded q s)
  frame : ∀ v : Address, ¬ b.state.Contains v →
    (v.toNat < b.actions.toNat+16 ∨ b.actions.toNat+24 ≤ v.toNat) →
    (v.toNat < b.actions.toNat+(24+start) ∨ b.actions.toNat+(24+s.count) ≤ v.toNat) →
    m v.toNat = initial v.toNat

variable {b : Buffers} {p : Profile} {m t initial : Bytes} {start : Nat}
    {v w : Address} {q : Request} {s s' : State} {e : Notice}

theorem Inputs.list {xs tx} (input : Inputs b m xs tx) (g : Geometry p b) :
    PublishedList b m m (readState b m xs).count (readRequest b m) (readState b m xs) :=
  ⟨input.source g,by simp [encoded,readState],input.valid.aligned,
    by simp [byteRun,encoded,readState],by intros;rfl⟩

theorem PublishedList.emit (lst : PublishedList b initial m start q s) (g : Geometry p b)
    (em : Emission b m t s.count e.size)
    (record : byteRun t (actionRecord b s.count).toNat (Notice.encode q.stream e)) :
    PublishedList b initial t start q (append s e) := by
  have hc := lst.count
  have hg := e.geometry
  have aligned := lst.aligned
  have end' : encoded q (append s e) = encoded q s ++ Notice.encode q.stream e := by
    simp [encoded,append]
  refine ⟨em.source g lst.source,?_,?_,?_,?_⟩
  · rw [end',List.length_append,Notice.encode_length]
    dsimp only [append];omega
  · dsimp only [append];omega
  · rw [end']
    apply byteRun.append
    · apply lst.records.keep
      intro i h₁ h₂
      exact em.outside i (by omega) (by omega)
    · have ready : ListReady b m s.count e.size :=
        ⟨em.enough,aligned,by omega,hg.2,lst.source.size,lst.source.offset,lst.source.count⟩
      rw [ready.position g] at record
      rwa [show b.actions.toNat+(24+start)+(encoded q s).length = b.actions.toNat+(24+s.count) by omega]
  · intro v hv h₁ h₂
    dsimp only [append] at h₂
    exact (em.outside _ h₁ (by omega)).trans (lst.frame v hv h₁ (by omega))

theorem PublishedList.advance (lst : PublishedList b initial m start q s) (g : Geometry p b)
    (away : ∀ x : Address, ¬ b.state.Contains x → t x.toNat = m x.toNat)
    (count : s'.count = s.count) (actions : s'.actions = s.actions) :
    PublishedList b initial t start q s' := by
  have same (x : Address) (hit : b.list.Contains x) : t x.toNat = m x.toNat :=
    away x (fun h => (List.pairwise_cons.mp g.apart).1 _ (by simp) x h hit)
  have bytes : encoded q s' = encoded q s := by rw [encoded,encoded,actions]
  refine ⟨⟨lst.source.extent,by rw [count];exact lst.source.packed,?_,?_,?_,lst.source.bound⟩,
    by rw [count,bytes,lst.count],by rw [count];exact lst.aligned,?_,?_⟩
  · rw [sameWord g.list (by simpa using g.headerRead (d := 0) (by decide)) same]
    exact lst.source.size
  · exact (sameWord g.list (g.headerRead (d := 8) (by decide)) same).trans lst.source.offset
  · erw [sameWord g.list (g.headerRead (d := 16) (by decide)) same,count]
    exact lst.source.count
  · rw [bytes]
    apply lst.records.keep
    intro i h₁ h₂
    have packed := lst.source.packed
    have used := lst.count
    have bound : b.actions.toNat + b.capacity ≤ 2^64 := g.list
    have eq : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rw [← eq]
    apply same
    simp only [Region.Contains,Buffers.list,eq]
    omega
  · intro x hx h₁ h₂
    rw [count] at h₂
    exact (away _ hx).trans (lst.frame _ hx h₁ h₂)

theorem PublishedList.store (lst : PublishedList b initial m start q s) (g : Geometry p b)
    (dst : inside b.state v 8) (w : Address)
    (count : s'.count = s.count) (actions : s'.actions = s.actions) :
    PublishedList b initial (written m v w) start q s' := by
  refine lst.advance g ?_ count actions
  intro x hx
  have miss : ¬ (v.toNat ≤ x.toNat ∧ x.toNat < v.toNat+8) := fun h => hx (submem dst h)
  exact if_neg miss

def afterOpen (q : Request) (s : State) :=
  setFlags (append s (.opened q.connection q.tag)) (flags s &&& ~~~2)

theorem PublishedList.opened (lst : PublishedList b initial m start q s) (g : Geometry p b)
    (enough : 40 ≤ room q s) :
    PublishedList b initial (Registered.opened b m q s.count (flags s)) start q (afterOpen q s) := by
  have data := lst.source.ready lst.aligned enough (by decide) (by decide)
  have out := lst.emit (e := .opened q.connection q.tag) g (data.taggedFrame g q) (data.taggedBytes g q)
  exact out.store g (g.streamRead (d := 48) (by decide) (by decide)) _ rfl rfl

end Quic.StreamTell.Registered
