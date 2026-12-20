import Proofs.QuicOnClientHelloARM64KeyStoreSites

namespace Quic.OnClientHello.ARM64.Inner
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
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

def keyStoreLog (p : Quic.Put24.Contract.Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1480,4,[]⟩,
   ⟨b.entry+1484,4,[]⟩,
   ⟨b.entry+1488,4,[(.write,cell p b 32,8)]⟩]

theorem keyStoreScope (e : Loaded l a) : Scoped os.profile a.b (keyStoreLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1480)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1484)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1488)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 32,8))
      (show writes os.profile a.b (cell os.profile a.b 32) 8 from
        .inr (.inl (g.frameWord (off := 32) (by cases os <;> decide) (by decide)))))) ?_
  exact .empty

theorem keyStore (e : Loaded l a) (c : Children Arm64.State) {tag : Nat}
    (entry : ElementAt a s (afterField .shareGroup) cur last xs ys q mark tag) :
    ∃ t, Route engine os.profile a.b c ((keyStoreLog os.profile a.b).map Observation.step) s t ∧
      FieldAt a t (guardOffset .shareLength) cur last q mark ∧
      Window a.b (bytes t.mem) cur last xs ys ∧
      reg t 21 = last ∧ reg t 25 = last ∧
      TagAt a t tag := by
  have h := entry.val
  have g := h.scan
  have f := g.exit
  have geo := e.geometry
  have r0 := at_inst1480 (s := s) e f.frame f.live f.pc
  let i := inst1480 s
  have pi : i.pc = a.b.entry+1484 := by
    change s.pc + 4 = _
    rw [f.pc,BitVec.add_assoc];rfl
  have r1 := at_inst1484 (s := i) e f.frame f.live pi
  let v := inst1484 i
  have pv : v.pc = a.b.entry+1488 := by
    change i.pc + 4 = _
    rw [pi,BitVec.add_assoc];rfl
  have aligned : v.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod v (by rw [show v.sp = _ from f.sp];exact geo.fp_aligned)
  let u := inst1488 v
  have addr : v.sp+32 = cell os.profile a.b 32 := by rw [show v.sp = _ from f.sp];rfl
  have ok : writes os.profile a.b (cell os.profile a.b 32) 8 :=
    .inr (.inl (geo.frameWord (by cases os <;> decide) (by decide)))
  have r2 := at_inst1488 (s := v) e f.frame f.live pv aligned
    (by rw [addr];exact Framed.write e f.frame _ _ ok)
  obtain ⟨fr,store⟩ := store_at (s := v) e f.frame (t := u) (w := BitVec.ofNat 64 tag) ok
    (by rw [← addr,← h.value];rfl)
  have p1 : u.pc = a.b.entry + 1492 := by
    change v.pc+4 = _
    rw [pv,BitVec.add_assoc];rfl
  have change := Edit.word (i := 32) geo (by cases os <;> decide) store
  have keep : Unpublished os.profile a.b (bytes s.mem) (bytes u.mem) :=
    fun v ok _ => change.outside geo (by cases os <;> decide) v ok
  have params : ∀ data, q.params = some data →
      wordAt (bytes u.mem) (cell os.profile a.b 40) = mark ∧
      wordAt (bytes u.mem) (cell os.profile a.b 48) = endOf mark data := by
    intro data eq
    rw [change.atWord geo (k := 40) (by cases os <;> decide) (by decide),change.atWord geo (k := 48) (by cases os <;> decide) (by decide)]
    exact g.params _ eq
  have path : Path engine os.profile a.b (keyStoreLog os.profile a.b) s u := by
    unfold keyStoreLog
    rw [← addr]
    exact r0.append (r1.append r2)
  refine ⟨_,.block path (keyStoreScope e),⟨⟨⟨fr,f.live,p1,f.sp,f.ambient,keptLocal geo change (by decide) f.bank⟩,
    g.outside.trans keep,g.deferred.preserved geo keep,g.conn,g.limit,g.work,g.tls,g.base,g.key,
    g.group,g.flags,params⟩,h.next,entry.endPtr⟩,⟨h.input.span.preserved geo keep,h.input.extent⟩,
    h.limit,entry.endPtr,?_⟩
  unfold TagAt
  rw [store,Quic.StreamFree.Registered.wordWritten]

end Quic.OnClientHello.ARM64.Inner
