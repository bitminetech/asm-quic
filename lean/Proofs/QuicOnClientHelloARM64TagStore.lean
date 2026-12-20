import Proofs.QuicOnClientHelloARM64Position

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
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

open Quic.TPRead (Wire)
variable {q : Offers} {mark cur : Address} {xs : Wire} {tag : Nat}

theorem keptLocal {m t : Bytes} {i j : Nat}
    (g : Geometry os.profile a.b) (edit : Edit os.profile a.b m t i j) (limit : j ≤ 64)
    (h : Saved os.profile a.b m (saved a.initial)) :
    Saved os.profile a.b t (saved a.initial) := by
  constructor
  intro k v mem
  have fits : k + 8 ≤ frame os.profile ∧ 64 ≤ k := by
    simp only [saved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
      cases os <;> decide
  rw [edit.atWord g fits.1 (.inr (Nat.le_trans limit fits.2)),h.value k v mem]

def positionLengthLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+752,4,[(.write,cell p b 32,8)]⟩,
   ⟨b.entry+756,4,[]⟩]

theorem positionLengthScope (e : Loaded l a) : Scoped os.profile a.b (positionLengthLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 752)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 32,8))
      (show writes os.profile a.b (cell os.profile a.b 32) 8 from
        .inr (.inl (g.frameWord (off := 32) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 756)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem positionLength (e : Loaded l a) (c : Children Arm64.State)
    (h : ValueAt a s 752 cur xs q mark tag) :
    ∃ t, Route engine os.profile a.b c ((positionLengthLog os.profile a.b).map Observation.step) s t ∧
      FieldAt a t (guardOffset .length) cur q mark ∧ Span a.b (bytes t.mem) cur xs ∧
      TagAt a t tag := by
  have g := h.scan
  have f := g.exit
  have geo := e.geometry
  have aligned : s.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod s (by rw [f.sp];exact geo.fp_aligned)
  let u := inst752 s
  have addr : s.sp+32 = cell os.profile a.b 32 := by rw [f.sp];rfl
  have ok : writes os.profile a.b (cell os.profile a.b 32) 8 :=
    .inr (.inl (geo.frameWord (by cases os <;> decide) (by decide)))
  have r0 := at_inst752 e f.frame f.live f.pc aligned
    (by rw [addr];exact Framed.write e f.frame _ _ ok)
  obtain ⟨fr,store⟩ := store_at e f.frame (t := u) (w := BitVec.ofNat 64 tag) ok
    (by rw [← addr,← h.value];rfl)
  have p1 : u.pc = a.b.entry + 756 := by
    change s.pc+4 = _
    rw [f.pc,BitVec.add_assoc];rfl
  have change := Edit.word (i := 32) geo (by cases os <;> decide) store
  have keep : Unpublished os.profile a.b (bytes s.mem) (bytes u.mem) :=
    fun v ok _ => change.outside geo (by cases os <;> decide) v ok
  have params : ∀ data, q.params = some data →
      wordAt (bytes u.mem) (cell os.profile a.b 40) = mark ∧
      wordAt (bytes u.mem) (cell os.profile a.b 48) = endOf mark data := by
    intro data eq
    rw [change.atWord geo (k := 40) (by cases os <;> decide) (by decide),change.atWord geo (k := 48) (by cases os <;> decide) (by decide)]
    exact g.params _ eq
  let t := inst756 u
  have r1 := at_inst756 e fr f.live p1
  have p2 : t.pc = a.b.entry + 760 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (positionLengthLog os.profile a.b) s t := by
    unfold positionLengthLog
    rw [← addr]
    exact r0.append r1
  refine ⟨_,.block path (positionLengthScope e),⟨⟨⟨fr,f.live,p2,f.sp,f.ambient,keptLocal geo change (by decide) f.bank⟩,
    g.outside.trans keep,g.deferred.preserved geo keep,g.conn,g.limit,g.work,g.tls,g.base,g.key,
    g.group,g.flags,params⟩,h.next,g.limit⟩,h.input.preserved geo keep,?_⟩
  change wordAt (bytes u.mem) _ = _
  rw [store,Quic.StreamFree.Registered.wordWritten]

end Quic.OnClientHello.ARM64
