import Proofs.QuicOnClientHelloMarkPair
import Proofs.QuicOnClientHelloARM64Duplicate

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
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

def saveParamsLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1856,4,[(.write,cell p b 40,16)]⟩,
   ⟨b.entry+1860,4,[]⟩,
   ⟨b.entry+1864,4,[]⟩]

theorem saveParamsScope (e : Loaded l a) : Scoped os.profile a.b (saveParamsLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1856)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 40,16))
      (show writes os.profile a.b (cell os.profile a.b 40) 16 from
        .inr (.inl (g.frameWord (off := 40) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 1860)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1864)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem saveParameters (e : Loaded l a) (c : Children Arm64.State)
    (h : MarkAt a s 1856 cur payload xs q mark) (fresh : q.params = none) :
    ∃ t, Route engine os.profile a.b c ((saveParamsLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t 660 (endOf cur payload) xs (remember q payload) cur := by
  have g := h.loop.scan
  have f := g.exit
  have geo := e.geometry
  have p0 : s.pc = a.b.entry + 1856 := f.pc
  have al := Quic.StreamAdvance.ARM64.spAligned_of_mod s (by rw [f.sp];exact geo.fp_aligned)
  have a0 : s.sp+40 = cell os.profile a.b 40 := by rw [f.sp];rfl
  have a1 : s.sp+40+8 = cell os.profile a.b 48 := by rw [a0,cell,cell,BitVec.add_assoc];rfl
  have ok0 : writes os.profile a.b (cell os.profile a.b 40) 8 :=
    .inr (.inl (geo.frameWord (off := 40) (by cases os <;> decide) (by decide)))
  have ok1 : writes os.profile a.b (cell os.profile a.b 48) 8 :=
    .inr (.inl (geo.frameWord (off := 48) (by cases os <;> decide) (by decide)))
  let u := inst1856 s
  have r0 := at_inst1856 e f.frame f.live p0 al
    (f.frame.write e _ _ (by rw [a0];exact ok0))
    (f.frame.write e _ _ (by rw [a1];exact ok1))
  change Path engine os.profile a.b [⟨a.b.entry + 1856,4,[(.write,s.sp+40,16)]⟩] s u at r0
  rw [a0] at r0
  let mid := {s with mem := s.mem.write64 (cell os.profile a.b 40) cur}
  obtain ⟨midF,lo⟩ := store_at e f.frame (t := mid) (w := cur) ok0 rfl
  obtain ⟨fr,hi⟩ := store_at e midF (t := u) (w := endOf cur payload) ok1
    (by dsimp only [mid];rw [← a0,← a1,← h.loop.cursor,← h.start];rfl)
  obtain ⟨edit,start,finish⟩ := markPair (d := 40) geo (by cases os <;> decide) lo hi
  have keep : Unpublished os.profile a.b (bytes s.mem) (bytes u.mem) :=
    fun v ok _ => edit.outside geo (by cases os <;> decide) v ok
  have p1 : u.pc = a.b.entry + 1860 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let v := inst1860 u
  have r1 := at_inst1860 e fr f.live p1
  have p2 : v.pc = a.b.entry + 1864 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let t := inst1864 v
  have r2 := at_inst1864 (s := v) e fr f.live p2
  have p3 : t.pc = a.b.entry + 660 := by
    change v.pc+(-1204) = _
    rw [p2,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (saveParamsLog os.profile a.b) s t :=
    r0.append (r1.append r2)
  refine ⟨t,.block path (saveParamsScope e),⟨⟨fr,f.live,p3,f.sp,f.ambient,keptLocal geo edit (by decide) f.bank⟩,
    g.outside.trans keep,?_,g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,?_,?_⟩,
    h.loop.input.preserved geo keep,h.loop.cursor⟩
  · exact rememberDeferred (h.input.preserved geo keep)
  · change reg s 23 ||| 16 = _
    rw [g.flags,rememberParams fresh]
  · intro data eq
    change some payload = some data at eq
    cases eq
    exact ⟨start,finish⟩

end Quic.OnClientHello.ARM64
